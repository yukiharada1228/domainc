import Registry
/-! Production worker: registered entries only. -/
def main : IO UInt32 := DomainC.Worker.main DomainC.Registry.entries
