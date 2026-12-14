import PMMSCore

def certificate222 : PMMSCertificate :=
  .split 5
    (.block 1 2 256)
    (.split 4
      (.block 1 2 288)
      (.block 1 2 320)
      (.block 0 2 272))
    (.block 0 2 288)

theorem checked222 : certificate222.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 2)) 6 (some 2)) = true := by
  decide +kernel
