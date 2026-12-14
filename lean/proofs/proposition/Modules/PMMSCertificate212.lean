import PMMSCore

def certificate212 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 144)
          (.block 1 2 260)
          (.block 0 2 276))
        (.split 2
          (.block 1 2 264)
          (.block 1 2 268)
          (.block 0 2 288))
        (.block 1 2 264))
      (.split 3
        (.split 2
          (.block 1 2 272)
          (.split 0
            (.block 0 1 152)
            (.block 0 1 152)
            (.block 0 1 144))
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.block 0 2 288)
            (.block 0 1 152)
            (.block 0 1 144))
          (.block 0 1 144)
          (.block 0 2 260))
        (.split 2
          (.block 0 2 268)
          (.block 0 1 144)
          (.block 0 2 268)))
      (.split 3
        (.block 1 2 272)
        (.block 1 2 280)
        (.block 1 2 280)))
    (.split 4
      (.split 3
        (.split 2
          (.block 0 2 280)
          (.block 0 1 144)
          (.block 0 1 128))
        (.split 2
          (.block 0 1 144)
          (.block 0 1 144)
          (.block 0 1 128))
        (.block 0 2 264))
      (.split 3
        (.split 2
          (.block 0 1 144)
          (.block 0 1 144)
          (.block 0 1 128))
        (.block 0 1 128)
        (.block 0 1 128))
      (.split 3
        (.block 0 2 264)
        (.block 0 1 128)
        (.block 0 2 264)))
    (.split 4
      (.block 1 2 288)
      (.split 3
        (.block 0 2 264)
        (.block 0 2 256)
        (.block 0 2 264))
      (.block 0 2 272))

theorem checked212 : certificate212.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 2)) 7 (some 1)) 6 (some 2)) = true := by
  decide +kernel
