import Lean
import Lean.Util.CollectAxioms

namespace ForwardCutAudit

open Lean Elab Command

private def kernelRefs : ConstantInfo → List Name
  | .inductInfo v => v.all ++ v.ctors
  | .ctorInfo v => [v.induct]
  | .recInfo v => v.all ++ v.rules.flatMap fun r => r.ctor :: r.rhs.getUsedConstants.toList
  | _ => []

partial def closure (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet := do
  match pending with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← closure env rest seen
    let some c := env.checked.get.find? n | throw s!"missing kernel constant {n}"
    let value := ((c.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    closure env (c.type.getUsedConstants.toList ++ value.toList ++ kernelRefs c ++ rest)
      (seen.insert n)

/-- Walk the kernel types and bodies before testing named suppliers and axioms. -/
def recordClosure (env : Environment) (root : Name) (required forbidden : List Name)
    (file : String) : CommandElabM Nat := do
  let reached ← match closure env [root] with
    | .ok names => pure names
    | .error message => throwError "{message}"
  for n in required do
    unless reached.contains n do throwError "Missing proof dependency: {n} in {root}"
  for n in forbidden do
    if reached.contains n then throwError "Forbidden proof dependency: {n} in {root}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let out ← IO.FS.Handle.mk file .write
  for n in reached.toArray.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "Missing dependency: {n}"
    if c.isUnsafe then throwError "Unsafe dependency: {n}"
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "Unauthorized kernel axiom: {n}"
    out.putStrLn n.toString
  out.flush
  return reached.size

end ForwardCutAudit
