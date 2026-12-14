import PMMSCore

def certificate100 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 320)
      (.split 3
        (.block 1 0 296)
        (.block 2 0 160)
        (.block 2 0 160))
      (.split 3
        (.block 1 0 288)
        (.block 2 0 160)
        (.block 1 0 288)))
    (.split 4
      (.split 3
        (.block 2 0 144)
        (.block 2 0 144)
        (.block 2 0 144))
      (.split 3
        (.block 2 0 136)
        (.block 2 1 256)
        (.split 2
          (.block 2 0 132)
          (.block 2 0 136)
          (.block 2 0 132)))
      (.split 3
        (.split 2
          (.block 2 0 152)
          (.block 2 0 144)
          (.block 2 0 152))
        (.split 2
          (.block 2 0 132)
          (.block 2 0 144)
          (.block 2 0 132))
        (.split 2
          (.block 2 0 152)
          (.block 2 0 144)
          (.split 0
            (.block 2 0 140)
            (.block 2 0 152)
            (.block 2 0 140)))))
    (.split 4
      (.split 3
        (.block 1 0 280)
        (.split 2
          (.block 1 0 280)
          (.block 2 0 160)
          (.block 2 0 148))
        (.split 2
          (.block 1 0 276)
          (.block 1 0 276)
          (.block 1 0 272)))
      (.split 3
        (.split 2
          (.block 2 0 140)
          (.block 2 0 160)
          (.block 2 0 140))
        (.split 2
          (.block 2 0 160)
          (.block 2 1 272)
          (.split 0
            (.block 2 0 133)
            (.block 2 0 160)
            (.block 2 0 133)))
        (.split 2
          (.block 2 0 140)
          (.block 2 1 272)
          (.split 0
            (.block 2 0 168)
            (.block 2 0 140)
            (.split 1
              (.block 1 0 274)
              (.block 2 0 168)
              (.block 2 0 161)))))
      (.split 3
        (.split 2
          (.block 1 0 268)
          (.block 2 0 152)
          (.split 0
            (.block 1 0 265)
            (.block 1 0 265)
            (.block 1 0 264)))
        (.split 2
          (.block 2 0 148)
          (.block 2 1 272)
          (.split 0
            (.block 2 0 161)
            (.block 2 0 148)
            (.split 1
              (.block 1 0 266)
              (.block 2 0 161)
              (.block 1 2 262))))
        (.split 2
          (.block 2 0 168)
          (.split 0
            (.block 2 0 168)
            (.block 2 0 152)
            (.split 1
              (.block 1 0 262)
              (.block 2 0 168)
              (.block 1 2 262)))
          (.split 0
            (.block 1 2 260)
            (.split 1
              (.block 1 0 259)
              (.block 1 2 262)
              (.block 1 2 262))
            (.block 1 2 264)))))

theorem checked100 : certificate100.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 1)) 7 (some 0)) 6 (some 0)) = true := by
  decide +kernel
