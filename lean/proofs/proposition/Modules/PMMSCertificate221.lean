import PMMSCore

def certificate221 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 80)
          (.block 1 2 260)
          (.block 0 2 276))
        (.split 2
          (.block 1 2 264)
          (.block 1 2 268)
          (.block 0 2 288))
        (.block 1 2 264))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.block 1 2 276)
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.block 0 2 288)
            (.block 0 1 88)
            (.block 0 1 80))
          (.block 0 1 80)
          (.block 0 2 260))
        (.block 1 2 280))
      (.block 1 2 272))
    (.split 4
      (.split 3
        (.split 2
          (.block 0 2 280)
          (.block 0 1 80)
          (.block 0 1 64))
        (.split 2
          (.block 0 1 80)
          (.block 0 1 80)
          (.block 0 1 64))
        (.block 0 2 264))
      (.split 3
        (.split 2
          (.block 0 1 80)
          (.block 0 1 80)
          (.block 0 1 64))
        (.block 0 1 64)
        (.block 0 1 64))
      (.split 3
        (.block 0 2 264)
        (.block 0 1 64)
        (.block 0 2 264)))
    (.split 4
      (.block 1 2 288)
      (.block 1 2 320)
      (.block 0 2 272))

theorem checked221 : certificate221.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 2)) 6 (some 1)) = true := by
  decide +kernel
