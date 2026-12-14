import PMMSCore

def certificate101 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.block 2 0 136)
        (.block 2 1 256)
        (.split 2
          (.block 2 0 132)
          (.block 2 0 136)
          (.block 2 0 132)))
      (.split 3
        (.block 2 1 256)
        (.block 2 1 264)
        (.block 2 1 264))
      (.split 3
        (.split 2
          (.block 2 0 132)
          (.block 2 0 136)
          (.block 2 0 132))
        (.block 2 1 264)
        (.split 2
          (.block 2 0 132)
          (.block 2 1 260)
          (.block 2 1 260))))
    (.split 4
      (.split 3
        (.block 2 1 256)
        (.block 2 1 264)
        (.block 2 1 264))
      (.block 2 1 272)
      (.split 3
        (.block 2 1 272)
        (.block 0 1 296)
        (.block 2 1 288)))
    (.split 4
      (.split 3
        (.split 2
          (.block 2 0 132)
          (.block 0 1 284)
          (.block 2 1 260))
        (.split 2
          (.block 2 0 144)
          (.block 0 1 284)
          (.block 2 1 288))
        (.split 2
          (.block 2 1 264)
          (.block 0 1 276)
          (.split 0
            (.block 2 1 288)
            (.block 0 1 273)
            (.block 0 2 152))))
      (.split 3
        (.split 2
          (.block 2 0 136)
          (.block 0 1 284)
          (.block 2 1 288))
        (.block 2 1 288)
        (.split 2
          (.block 2 1 288)
          (.block 0 1 276)
          (.block 2 1 268)))
      (.split 3
        (.split 2
          (.block 2 1 272)
          (.block 0 1 268)
          (.split 0
            (.block 2 1 288)
            (.block 0 1 265)
            (.block 0 2 152)))
        (.split 2
          (.block 2 1 288)
          (.block 0 1 268)
          (.block 2 1 268))
        (.split 2
          (.split 0
            (.block 2 0 137)
            (.block 0 1 261)
            (.block 2 1 273))
          (.block 0 1 260)
          (.split 0
            (.block 0 2 152)
            (.block 0 1 257)
            (.block 0 2 152)))))

theorem checked101 : certificate101.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 1)) 7 (some 0)) 6 (some 1)) = true := by
  decide +kernel
