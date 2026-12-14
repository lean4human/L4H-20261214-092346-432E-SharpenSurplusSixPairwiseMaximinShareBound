import PMMSCore

def certificate200 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 144)
      (.block 1 0 144)
      (.block 1 0 128))
    (.split 4
      (.split 3
        (.block 1 0 152)
        (.block 1 0 152)
        (.block 1 0 144))
      (.split 3
        (.split 2
          (.block 1 0 160)
          (.block 1 0 160)
          (.block 1 0 152))
        (.split 2
          (.block 2 0 260)
          (.split 0
            (.block 2 0 257)
            (.block 2 1 260)
            (.block 2 1 260))
          (.split 0
            (.block 1 0 160)
            (.split 1
              (.block 1 0 153)
              (.block 1 0 153)
              (.block 1 0 160))
            (.split 1
              (.block 1 0 160)
              (.block 1 0 160)
              (.block 1 0 152))))
        (.split 2
          (.block 1 0 148)
          (.split 0
            (.block 1 0 149)
            (.block 2 1 260)
            (.block 1 0 148))
          (.split 0
            (.block 1 0 145)
            (.block 1 0 145)
            (.block 1 0 144))))
      (.split 3
        (.split 2
          (.block 1 0 140)
          (.block 1 0 140)
          (.block 1 0 136))
        (.split 2
          (.block 1 0 140)
          (.split 0
            (.block 1 0 141)
            (.block 1 0 141)
            (.block 1 0 140))
          (.block 1 2 260))
        (.split 2
          (.block 1 0 132)
          (.block 1 2 260)
          (.block 1 2 260))))
    (.split 4
      (.block 1 0 128)
      (.split 3
        (.block 1 0 136)
        (.block 1 0 136)
        (.block 1 0 128))
      (.block 1 0 128))

theorem checked200 : certificate200.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 0)) 6 (some 0)) = true := by
  decide +kernel
