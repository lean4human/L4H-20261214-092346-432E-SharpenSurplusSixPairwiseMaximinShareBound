import PMMSCore

def certificate220 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 64)
      (.block 1 2 256)
      (.block 1 2 256))
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 80)
          (.block 1 2 260)
          (.block 0 2 284))
        (.split 2
          (.block 1 2 264)
          (.block 1 2 268)
          (.block 0 2 276))
        (.block 1 2 264))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.block 1 2 276)
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.block 1 2 280)
            (.block 1 2 280)
            (.block 0 2 261))
          (.split 0
            (.block 0 1 88)
            (.block 0 1 88)
            (.block 0 1 80))
          (.block 0 2 260))
        (.block 1 2 280))
      (.block 1 2 272))
    (.block 1 2 256)

theorem checked220 : certificate220.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 2)) 6 (some 0)) = true := by
  decide +kernel
