import DomainC.Model.MachineData
import DomainC.IR.Json
import DomainC.Protocol.V1
/-!
# Verification gate types (#46)

Code generators accept only `VerifiedMachine` / `VerifiedIR`, whose
constructors are private to this module. The only way to obtain one is
`certify…`, which requires a non-empty obligation list in which every
obligation is `proved` and no diagnostics. This guards against generating
from unchecked input by mistake; it is not a defence against code that
fabricates obligation records.
-/
namespace DomainC.Verification
open DomainC.Protocol

structure VerifiedMachine where
  private mk ::
  entry : String
  data : MachineData

structure VerifiedIR where
  private mk ::
  entry : String
  defs : List IR.Def

def gateOk (obs : Array Obligation) (diags : Array Diagnostic) : Except String Unit := do
  unless diags.isEmpty do throw "verification gate: diagnostics present"
  if obs.isEmpty then throw "verification gate: no proof obligations"
  for o in obs do
    unless o.status == "proved" do throw s!"verification gate: obligation {o.id} is {o.status}"

def certifyMachine (entry : String) (data : MachineData) (obs : Array Obligation)
    (diags : Array Diagnostic) : Except String VerifiedMachine := do
  gateOk obs diags
  return ⟨entry, data⟩

def certifyIR (entry : String) (defs : List IR.Def) (obs : Array Obligation)
    (diags : Array Diagnostic) : Except String VerifiedIR := do
  gateOk obs diags
  return ⟨entry, defs⟩

end DomainC.Verification
