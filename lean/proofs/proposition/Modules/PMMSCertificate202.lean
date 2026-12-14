import PMMSCore

def certificate202 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 128)
      (.block 1 2 256)
      (.block 1 2 256))
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 144)
          (.block 1 2 260)
          (.block 0 2 284))
        (.split 2
          (.block 1 2 264)
          (.block 1 2 268)
          (.block 0 2 276))
        (.block 1 2 264))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.split 0
            (.block 1 2 272)
            (.block 0 1 152)
            (.block 0 2 265))
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.block 1 2 272)
            (.block 1 2 273)
            (.block 0 2 261))
          (.split 0
            (.block 0 1 152)
            (.block 0 1 152)
            (.block 0 1 144))
          (.block 0 2 260))
        (.split 2
          (.block 1 2 272)
          (.block 1 2 276)
          (.block 0 2 268)))
      (.block 1 2 272))
    (.block 1 2 256)

theorem checked202 : certificate202.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 0)) 6 (some 2)) = true := by
  decide +kernel
