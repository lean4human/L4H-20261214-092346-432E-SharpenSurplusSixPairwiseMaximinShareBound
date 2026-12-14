import PMMSCore

def certificate211 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 141)
            (.block 0 1 168))
          (.block 0 1 168)
          (.split 0
            (.block 0 1 153)
            (.block 0 1 153)
            (.block 0 1 160)))
        (.split 2
          (.split 0
            (.block 0 1 141)
            (.block 0 1 141)
            (.block 0 1 168))
          (.block 0 1 168)
          (.block 0 1 160))
        (.split 2
          (.split 0
            (.block 0 1 176)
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
            (.block 0 1 141)
            (.block 0 1 141)
            (.block 0 1 168))
          (.block 0 1 168)
          (.block 0 1 160))
        (.split 2
          (.block 0 1 168)
          (.block 0 1 168)
          (.block 0 1 160))
        (.split 2
          (.block 0 1 148)
          (.block 0 1 148)
          (.block 0 1 160)))
      (.split 3
        (.split 2
          (.split 0
            (.block 0 1 168)
            (.block 0 1 168)
            (.block 0 1 160))
          (.block 0 1 160)
          (.block 0 2 272))
        (.split 2
          (.block 0 1 160)
          (.block 0 1 160)
          (.block 0 1 160))
        (.split 2
          (.split 0
            (.block 0 1 133)
            (.block 0 1 133)
            (.block 0 1 160))
          (.block 0 1 160)
          (.block 0 2 272))))
    (.split 4
      (.split 3
        (.block 0 1 160)
        (.block 0 1 160)
        (.block 0 1 160))
      (.block 0 1 160)
      (.split 3
        (.block 0 1 160)
        (.block 0 1 160)
        (.block 0 1 160)))
    (.split 4
      (.split 3
        (.split 2
          (.block 0 1 132)
          (.block 0 1 132)
          (.block 0 1 144))
        (.block 0 1 144)
        (.split 2
          (.block 0 1 132)
          (.block 0 1 132)
          (.block 0 1 144)))
      (.split 3
        (.block 0 1 144)
        (.block 0 1 144)
        (.block 0 1 144))
      (.split 3
        (.split 2
          (.block 0 1 132)
          (.block 0 1 132)
          (.block 0 1 136))
        (.block 0 1 136)
        (.block 0 1 128)))

theorem checked211 : certificate211.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 1)) 6 (some 1)) = true := by
  decide +kernel
