import Sheet.Proofs.History

/-! The engine that the demo runs, together with the proof that it is correct. -/

def Sheet.verified : Sheet.Verified where
  engine := Sheet.Impl.engine
  correct := Sheet.Impl.engine_correct
