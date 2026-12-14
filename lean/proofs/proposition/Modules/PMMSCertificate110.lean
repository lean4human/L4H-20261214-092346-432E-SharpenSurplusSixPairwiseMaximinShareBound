import PMMSCore

def certificate110 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.block 2 0 64)
        (.block 2 0 64)
        (.split 2
          (.block 2 0 80)
          (.block 2 0 64)
          (.block 2 0 80)))
      (.split 3
        (.block 2 0 64)
        (.block 2 1 264)
        (.block 2 1 264))
      (.split 3
        (.split 2
          (.block 2 0 80)
          (.block 2 0 64)
          (.block 2 0 80))
        (.split 2
          (.block 2 0 80)
          (.block 0 1 292)
          (.block 2 1 260))
        (.split 2
          (.block 2 0 80)
          (.block 2 1 260)
          (.split 0
            (.block 2 0 68)
            (.block 0 1 289)
            (.block 2 1 265)))))
    (.split 4
      (.split 3
        (.block 2 1 256)
        (.block 2 1 264)
        (.block 2 1 264))
      (.block 2 1 272)
      (.split 3
        (.block 2 1 272)
        (.block 0 1 296)
        (.split 2
          (.block 0 1 320)
          (.block 0 1 320)
          (.block 0 1 288))))
    (.split 4
      (.split 3
        (.split 2
          (.block 2 0 80)
          (.block 0 1 284)
          (.split 0
            (.block 2 0 68)
            (.block 0 1 281)
            (.block 2 1 288)))
        (.split 2
          (.block 2 0 80)
          (.block 0 1 284)
          (.block 2 1 288))
        (.split 2
          (.block 2 0 80)
          (.block 0 1 276)
          (.split 0
            (.block 2 1 288)
            (.block 0 1 273)
            (.block 0 2 88))))
      (.split 3
        (.split 2
          (.block 2 0 72)
          (.block 0 1 284)
          (.block 2 1 288))
        (.block 2 1 288)
        (.split 2
          (.block 2 1 288)
          (.block 0 1 276)
          (.block 2 1 268)))
      (.split 3
        (.split 2
          (.block 2 1 272)
          (.block 0 1 268)
          (.split 0
            (.block 2 1 288)
            (.block 0 1 265)
            (.block 0 2 88)))
        (.split 2
          (.block 2 1 288)
          (.block 0 1 268)
          (.split 0
            (.block 0 1 265)
            (.block 0 1 265)
            (.block 0 1 264)))
        (.split 2
          (.split 0
            (.block 2 0 68)
            (.block 0 1 261)
            (.block 2 1 273))
          (.block 0 1 260)
          (.split 0
            (.block 0 2 88)
            (.block 0 1 257)
            (.block 0 2 88)))))

theorem checked110 : certificate110.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 1)) 7 (some 1)) 6 (some 0)) = true := by
  decide +kernel
