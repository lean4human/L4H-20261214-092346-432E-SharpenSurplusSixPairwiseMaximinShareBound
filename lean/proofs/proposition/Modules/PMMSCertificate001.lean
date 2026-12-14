import PMMSCore

def certificate001 : PMMSCertificate :=
  .split 5
    (.split 4
      (.block 1 0 320)
      (.block 1 0 320)
      (.block 1 0 288))
    (.split 4
      (.split 3
        (.block 1 0 296)
        (.block 2 0 256)
        (.block 2 0 264))
      (.split 3
        (.block 2 0 256)
        (.block 2 1 64)
        (.split 2
          (.block 2 0 264)
          (.block 2 0 256)
          (.block 2 0 264)))
      (.split 3
        (.split 2
          (.block 1 0 320)
          (.block 2 0 264)
          (.block 1 0 288))
        (.split 2
          (.block 2 0 272)
          (.block 2 0 256)
          (.block 2 0 272))
        (.split 2
          (.block 1 0 288)
          (.block 2 0 264)
          (.split 0
            (.block 1 0 288)
            (.block 2 0 260)
            (.block 2 0 265)))))
    (.split 4
      (.block 1 0 272)
      (.split 3
        (.block 1 0 280)
        (.split 2
          (.block 1 0 280)
          (.block 2 0 256)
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

theorem checked001 : certificate001.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 0)) 6 (some 1)) = true := by
  decide +kernel
