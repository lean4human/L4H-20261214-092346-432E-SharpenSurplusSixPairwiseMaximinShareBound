import PMMSCore

def certificate112 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.split 2
          (.split 0
            (.block 2 0 68)
            (.block 0 1 304)
            (.block 0 1 276))
          (.block 0 1 276)
          (.split 0
            (.block 0 1 288)
            (.block 0 1 288)
            (.block 0 1 280)))
        (.split 2
          (.block 2 1 264)
          (.block 0 1 276)
          (.block 0 1 280))
        (.split 2
          (.split 0
            (.block 0 1 261)
            (.block 0 1 261)
            (.block 0 1 288))
          (.block 0 1 288)
          (.split 0
            (.block 0 1 273)
            (.block 0 1 273)
            (.block 0 1 272))))
      (.split 3
        (.split 2
          (.block 0 1 276)
          (.block 0 1 276)
          (.block 0 1 280))
        (.split 2
          (.block 0 1 276)
          (.block 0 1 276)
          (.block 0 1 280))
        (.split 2
          (.block 0 1 288)
          (.block 0 1 288)
          (.block 0 1 272)))
      (.split 3
        (.split 2
          (.split 0
            (.block 0 1 261)
            (.block 0 1 261)
            (.block 0 1 268))
          (.block 0 1 268)
          (.split 0
            (.block 0 1 265)
            (.block 0 1 265)
            (.block 0 1 264)))
        (.split 2
          (.block 0 1 268)
          (.block 0 1 268)
          (.block 0 1 264))
        (.split 2
          (.split 0
            (.block 0 1 288)
            (.block 0 1 288)
            (.block 0 1 260))
          (.block 0 1 260)
          (.block 0 2 80))))
    (.split 4
      (.split 3
        (.block 0 1 280)
        (.block 0 1 280)
        (.block 0 1 272))
      (.block 0 1 272)
      (.split 3
        (.block 0 1 264)
        (.block 0 1 264)
        (.block 0 1 256)))
    (.split 4
      (.split 3
        (.split 2
          (.block 0 1 280)
          (.block 0 1 280)
          (.block 0 1 264))
        (.block 0 1 264)
        (.split 2
          (.block 0 1 272)
          (.block 0 1 272)
          (.block 0 1 256)))
      (.split 3
        (.block 0 1 264)
        (.block 0 1 264)
        (.block 0 1 256))
      (.split 3
        (.split 2
          (.block 0 1 264)
          (.block 0 1 264)
          (.block 0 1 256))
        (.block 0 1 256)
        (.block 0 1 256)))

theorem checked112 : certificate112.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 1)) 7 (some 1)) 6 (some 2)) = true := by
  decide +kernel
