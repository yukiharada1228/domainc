import DomainC.Model.Machine
import DomainC.Backend.TypeScript
/-!
# Mermaid state diagram (P1)

Generated from the same derived transition table as the TypeScript code.
Successful transitions only by default; `showErrors` adds failing pairs as
self-loops labelled with the error. Terminal states (no successful command)
get an edge to `[*]`.
-/
namespace DomainC.Graph.Mermaid
open DomainC

def emit (M : Machine) (showErrors : Bool := false) : Except String String := do
  Backend.TypeScript.validate M
  let id := fun (s : M.State) => FiniteEnum.ident s
  let mut out : Array String := #["stateDiagram-v2"]
  out := out.push s!"  [*] --> {id M.initial}"
  for r in M.table do
    match r.result with
    | .ok s' => out := out.push s!"  {id r.src} --> {id s'} : {FiniteEnum.ident r.cmd}"
    | .error e =>
      if showErrors then
        out := out.push s!"  {id r.src} --> {id r.src} : {FiniteEnum.ident r.cmd} / error {FiniteEnum.ident e}"
  for s in FiniteEnum.all (α := M.State) do
    if M.isTerminal s then out := out.push s!"  {id s} --> [*]"
  return "\n".intercalate out.toList ++ "\n"

end DomainC.Graph.Mermaid
