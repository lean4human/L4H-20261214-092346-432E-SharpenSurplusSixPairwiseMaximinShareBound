import PMMSCore

def certificate022 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 256)
      (.split 3
        (.block 1 0 256)
        (.block 1 0 256)
        (.block 1 0 256))
      (.block 1 2 128))
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 260)
          (.block 1 0 260)
          (.block 0 2 284))
        (.split 2
          (.block 1 0 260)
          (.split 0
            (.block 1 0 264)
            (.block 0 1 280)
            (.block 0 2 273))
          (.block 0 2 276))
        (.split 2
          (.block 1 0 256)
          (.block 1 2 140)
          (.block 0 2 284)))
      (.split 3
        (.split 2
          (.split 0
            (.block 1 0 264)
            (.block 1 0 264)
            (.block 0 2 269))
          (.split 0
            (.block 1 2 148)
            (.block 0 1 280)
            (.block 0 2 265))
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.split 1
              (.block 1 0 262)
              (.block 1 2 160)
              (.block 0 2 263))
            (.split 1
              (.block 1 2 160)
              (.block 1 2 153)
              (.block 0 2 262))
            (.block 0 2 261))
          (.split 0
            (.split 1
              (.block 0 1 260)
              (.block 0 1 260)
              (.block 0 1 280))
            (.block 0 1 280)
            (.block 0 1 272))
          (.block 0 2 260))
        (.split 2
          (.block 1 2 152)
          (.block 1 2 160)
          (.block 0 2 268)))
      (.split 3
        (.block 1 2 144)
        (.block 1 2 152)
        (.block 1 2 152)))
    (.split 4
      (.block 1 2 128)
      (.block 1 2 144)
      (.block 1 2 144))

theorem checked022 : certificate022.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 2)) 6 (some 2)) = true := by
  decide +kernel
