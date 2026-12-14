import PMMSCore

def certificate020 : PMMSCertificate :=
  .split 5
    (.block 1 0 256)
    (.split 4
      (.block 1 0 272)
      (.split 3
        (.split 2
          (.block 1 0 276)
          (.block 1 0 276)
          (.block 1 0 272))
        (.split 2
          (.block 1 0 276)
          (.block 2 1 132)
          (.split 0
            (.block 1 0 273)
            (.block 1 0 273)
            (.block 1 0 272)))
        (.split 2
          (.block 1 0 272)
          (.split 0
            (.block 1 0 273)
            (.block 1 0 273)
            (.block 1 0 272))
          (.block 1 0 272)))
      (.split 3
        (.block 1 0 264)
        (.split 2
          (.block 1 0 268)
          (.block 1 0 268)
          (.block 1 0 264))
        (.split 2
          (.block 1 0 260)
          (.block 1 0 260)
          (.block 1 0 256))))
    (.split 4
      (.block 1 0 256)
      (.block 1 0 256)
      (.block 1 0 256))

theorem checked020 : certificate020.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 2)) 6 (some 0)) = true := by
  decide +kernel
