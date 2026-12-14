import PMMSCore

def certificate201 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.block 1 0 152)
        (.split 2
          (.block 1 0 160)
          (.block 1 0 160)
          (.block 1 0 152))
        (.block 1 0 144))
      (.split 3
        (.split 2
          (.block 1 0 160)
          (.split 0
            (.block 1 0 192)
            (.block 1 0 192)
            (.block 1 0 160))
          (.block 1 0 152))
        (.split 2
          (.block 2 0 260)
          (.block 2 1 260)
          (.split 0
            (.block 2 0 288)
            (.block 2 1 273)
            (.split 1
              (.block 0 2 290)
              (.block 0 2 288)
              (.block 0 2 290))))
        (.split 2
          (.split 0
            (.block 1 0 149)
            (.block 1 0 149)
            (.block 1 0 148))
          (.split 0
            (.block 2 0 265)
            (.block 0 1 176)
            (.split 1
              (.block 1 0 160)
              (.block 0 1 162)
              (.block 0 1 148)))
          (.split 0
            (.block 1 0 145)
            (.split 1
              (.block 1 0 147)
              (.block 1 0 147)
              (.block 0 2 288))
            (.block 0 2 261))))
      (.split 3
        (.split 2
          (.block 1 0 140)
          (.block 1 0 140)
          (.block 1 0 136))
        (.split 2
          (.split 0
            (.block 1 0 141)
            (.block 1 0 141)
            (.block 1 0 140))
          (.split 0
            (.block 1 0 141)
            (.block 0 1 168)
            (.block 1 2 261))
          (.block 1 2 264))
        (.split 2
          (.block 1 2 264)
          (.block 1 2 264)
          (.block 1 2 264))))
    (.split 4
      (.split 3
        (.split 2
          (.block 2 0 260)
          (.block 2 1 260)
          (.split 0
            (.block 2 0 265)
            (.block 0 1 153)
            (.block 0 2 273)))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 141)
            (.block 2 0 260))
          (.block 0 1 168)
          (.split 0
            (.block 0 1 153)
            (.block 0 1 153)
            (.block 0 1 160)))
        (.split 2
          (.split 0
            (.block 2 0 265)
            (.block 2 0 260)
            (.split 1
              (.block 1 0 160)
              (.block 0 1 162)
              (.block 1 2 266)))
          (.block 0 1 148)
          (.split 0
            (.split 1
              (.block 0 1 160)
              (.block 0 1 160)
              (.block 0 1 160))
            (.block 0 1 160)
            (.block 0 2 273))))
      (.split 3
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 141)
            (.block 2 0 260))
          (.block 0 1 168)
          (.split 0
            (.block 0 1 153)
            (.block 0 1 153)
            (.block 0 1 160)))
        (.split 2
          (.block 2 1 288)
          (.block 0 1 168)
          (.block 0 1 160))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 176)
            (.block 0 1 148))
          (.block 0 1 148)
          (.split 0
            (.block 0 1 160)
            (.block 0 1 160)
            (.block 0 1 160))))
      (.split 3
        (.split 2
          (.split 0
            (.block 2 0 265)
            (.block 0 1 168)
            (.split 1
              (.block 1 2 272)
              (.block 0 1 142)
              (.block 0 1 160)))
          (.block 0 1 160)
          (.split 0
            (.split 1
              (.block 0 1 160)
              (.block 0 1 160)
              (.block 0 1 160))
            (.block 0 1 160)
            (.block 0 2 273)))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 168)
            (.block 0 1 160))
          (.block 0 1 160)
          (.split 0
            (.block 0 1 160)
            (.block 0 1 160)
            (.block 0 1 160)))
        (.split 2
          (.split 0
            (.split 1
              (.block 1 2 272)
              (.block 1 2 274)
              (.block 1 2 274))
            (.block 0 1 133)
            (.block 0 2 273))
          (.block 0 1 160)
          (.block 0 2 280))))
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 144)
          (.block 1 2 260)
          (.block 1 0 136))
        (.split 2
          (.block 1 2 264)
          (.split 0
            (.block 1 2 268)
            (.block 0 1 140)
            (.block 0 1 132))
          (.block 0 2 288))
        (.block 1 2 264))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.split 0
            (.block 1 2 272)
            (.block 0 1 140)
            (.block 0 1 132))
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.split 1
              (.block 1 2 272)
              (.block 1 2 274)
              (.block 1 2 274))
            (.block 0 1 140)
            (.block 0 2 288))
          (.block 0 1 132)
          (.block 0 2 260))
        (.split 2
          (.block 1 2 272)
          (.block 1 2 276)
          (.block 0 2 268)))
      (.split 3
        (.block 1 2 272)
        (.block 1 2 272)
        (.block 1 2 272)))

theorem checked201 : certificate201.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 0)) 6 (some 1)) = true := by
  decide +kernel
