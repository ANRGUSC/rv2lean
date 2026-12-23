import EmonBinary32

/-- Read one unsigned decimal value per line. The host compares the model
with an independent binary32 encoding, never with the app ROM. -/
def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if let some u := line.toNat? then
      IO.println (EmonBinary32.encode u)
