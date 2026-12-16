import DomainC.Backend.TypeScript
/-!
# Mermaid state diagram

Generated from the same verified machine data as the TypeScript code.
Successful transitions only by default; `showErrors` adds failing pairs as
self-loops labelled with the error. Terminal states (no successful command)
get an edge to `[*]`.
-/
namespace DomainC.Graph.Mermaid
open DomainC DomainC.Verification

def emit (v : VerifiedMachine) (showErrors : Bool := false) : Except String String := do
  let d := v.data
  Backend.TypeScript.validate d
  let mut out : Array String := #["stateDiagram-v2"]
  out := out.push s!"  [*] --> {d.initial}"
  let evs ← if d.rowEvents.length == d.rows.length then pure d.rowEvents
    else if d.rowEvents.isEmpty then pure (d.rows.map fun _ => [])
    else throw "event table length does not match the transition table"
  for ((s, c, ok, t), es) in d.rows.zip evs do
    let label := if es.isEmpty then c else s!"{c} / {", ".intercalate es}"
    if ok then out := out.push s!"  {s} --> {t} : {label}"
    else if showErrors then out := out.push s!"  {s} --> {s} : {c} / error {t}"
  for s in d.states do
    unless d.rows.any (fun (s', _, ok, _) => s' == s && ok) do
      out := out.push s!"  {s} --> [*]"
  return "\n".intercalate out.toList ++ "\n"

end DomainC.Graph.Mermaid
