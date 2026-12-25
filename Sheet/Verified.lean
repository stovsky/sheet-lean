import Sheet.Proofs.History

/-! The engine that the demo runs, together with the proof that it is correct. -/
namespace Sheet

def verified : Verified where
  engine := impl
  correct := Impl.impl_correct

end Sheet
