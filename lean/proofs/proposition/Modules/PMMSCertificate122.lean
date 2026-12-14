import PMMSCore

def certificate122 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.split 2
          (.split 0
            (.block 1 0 264)
            (.block 0 2 168)
            (.block 0 2 141))
          (.split 0
            (.block 0 2 153)
            (.block 0 1 280)
            (.block 0 1 272))
          (.block 0 2 168))
        (.split 2
          (.split 0
            (.block 0 2 176)
            (.block 0 2 148)
            (.block 0 2 176))
          (.split 0
            (.block 0 1 280)
            (.block 0 1 280)
            (.block 0 1 272))
          (.block 0 2 148))
        (.split 2
          (.split 0
            (.block 0 2 141)
            (.block 0 2 168)
            (.block 0 2 141))
          (.block 0 2 160)
          (.block 0 2 168)))
      (.split 3
        (.split 2
          (.split 0
            (.block 0 2 168)
            (.block 0 1 280)
            (.block 0 2 168))
          (.block 0 1 272)
          (.block 0 2 160))
        (.split 2
          (.split 0
            (.block 0 2 133)
            (.block 0 1 280)
            (.block 0 1 272))
          (.block 0 1 272)
          (.block 0 2 160))
        (.split 2
          (.block 0 2 160)
          (.block 0 1 272)
          (.block 0 2 160)))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.block 0 2 160)
          (.block 0 2 168))
        (.split 2
          (.block 0 2 148)
          (.block 0 1 264)
          (.block 0 2 148))
        (.block 1 2 280)))
    (.split 4
      (.split 3
        (.split 2
          (.block 0 2 132)
          (.block 0 1 272)
          (.block 0 1 256))
        (.split 2
          (.block 0 1 272)
          (.block 0 1 272)
          (.block 0 1 256))
        (.block 0 2 144))
      (.split 3
        (.split 2
          (.block 0 1 272)
          (.block 0 1 272)
          (.block 0 1 256))
        (.block 0 1 256)
        (.block 0 1 256))
      (.split 3
        (.block 0 2 144)
        (.block 0 1 256)
        (.block 0 2 144)))
    (.split 4
      (.split 3
        (.block 0 2 160)
        (.block 0 2 160)
        (.block 0 2 160))
      (.split 3
        (.block 0 2 160)
        (.block 0 2 160)
        (.block 0 2 160))
      (.block 0 2 160))

theorem checked122 : certificate122.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 1)) 7 (some 2)) 6 (some 2)) = true := by
  decide +kernel
