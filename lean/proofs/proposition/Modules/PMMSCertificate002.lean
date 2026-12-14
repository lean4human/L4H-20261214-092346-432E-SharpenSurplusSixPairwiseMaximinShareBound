import PMMSCore

def certificate002 : PMMSCertificate :=
  .split 5
    (.block 1 0 256)
    (.split 4
      (.block 1 0 272)
      (.split 3
        (.block 1 0 280)
        (.split 2
          (.block 1 0 280)
          (.split 0
            (.block 1 0 277)
            (.block 2 0 256)
            (.block 1 0 280))
          (.split 0
            (.block 1 0 280)
            (.block 1 0 280)
            (.block 1 0 280)))
        (.split 2
          (.block 1 0 276)
          (.block 1 0 276)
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

theorem checked002 : certificate002.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 0)) 6 (some 2)) = true := by
  decide +kernel
