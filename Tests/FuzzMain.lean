import Sheet.Engine
import Tests.Fuzz

/-- Fuzzes the engine directly, without needing its proofs. Used to test engines with planted bugs. -/
def main := Sheet.Fuzz.main Sheet.Impl.engine
