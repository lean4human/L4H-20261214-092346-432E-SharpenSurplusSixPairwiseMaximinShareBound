import PMMSCore

def certificate011 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.block 2 0 256)
        (.block 2 0 256)
        (.split 2
          (.block 1 0 292)
          (.block 2 0 256)
          (.block 2 0 272)))
      (.split 3
        (.block 2 0 256)
        (.block 2 1 144)
        (.block 2 1 144))
      (.split 3
        (.split 2
          (.block 2 0 272)
          (.block 2 0 256)
          (.block 2 0 272))
        (.split 2
          (.block 2 0 272)
          (.block 0 1 292)
          (.block 2 1 152))
        (.split 2
          (.block 2 0 272)
          (.block 2 0 256)
          (.split 0
            (.block 2 0 260)
            (.block 0 1 289)
            (.block 2 0 260)))))
    (.split 4
      (.split 3
        (.block 2 1 160)
        (.block 2 1 160)
        (.block 2 1 160))
      (.block 2 1 160)
      (.split 3
        (.block 2 1 160)
        (.block 2 1 152)
        (.split 2
          (.block 0 1 320)
          (.block 0 1 320)
          (.block 0 1 288))))
    (.split 4
      (.split 3
        (.split 2
          (.block 2 0 272)
          (.block 0 1 284)
          (.split 0
            (.block 2 0 260)
            (.block 0 1 281)
            (.block 2 0 260)))
        (.split 2
          (.block 2 0 272)
          (.block 0 1 284)
          (.block 2 1 140))
        (.split 2
          (.block 2 0 272)
          (.block 0 1 276)
          (.split 0
            (.block 2 0 260)
            (.block 0 1 273)
            (.block 0 2 280))))
      (.split 3
        (.split 2
          (.block 2 0 264)
          (.block 0 1 284)
          (.block 2 1 148))
        (.block 2 1 152)
        (.split 2
          (.block 2 1 152)
          (.block 0 1 276)
          (.split 0
            (.block 0 1 273)
            (.block 0 1 273)
            (.block 0 1 272))))
      (.split 3
        (.split 2
          (.block 2 0 272)
          (.block 0 1 268)
          (.split 0
            (.block 2 0 260)
            (.block 0 1 265)
            (.block 0 2 280)))
        (.split 2
          (.block 2 1 152)
          (.block 0 1 268)
          (.split 0
            (.block 0 1 265)
            (.block 0 1 265)
            (.block 0 1 264)))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 261)
            (.split 1
              (.block 2 0 260)
              (.block 0 1 262)
              (.block 2 1 168)))
          (.block 0 1 260)
          (.split 0
            (.split 1
              (.block 0 2 260)
              (.block 0 1 259)
              (.block 0 2 260))
            (.block 0 1 257)
            (.block 0 2 280)))))

theorem checked011 : certificate011.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 1)) 6 (some 1)) = true := by
  decide +kernel
