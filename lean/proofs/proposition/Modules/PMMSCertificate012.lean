import PMMSCore

def certificate012 : PMMSCertificate :=
  .split 5
    (.split 4
      (.split 3
        (.block 1 0 280)
        (.split 2
          (.block 1 0 280)
          (.block 1 0 280)
          (.block 1 0 280))
        (.block 1 0 272))
      (.split 3
        (.split 2
          (.block 1 0 280)
          (.block 1 0 280)
          (.block 1 0 280))
        (.split 2
          (.block 2 0 260)
          (.block 2 1 152)
          (.split 0
            (.block 1 0 280)
            (.block 2 0 260)
            (.split 1
              (.block 1 0 280)
              (.block 1 0 280)
              (.block 0 2 290))))
        (.split 2
          (.block 1 0 276)
          (.split 0
            (.block 1 0 276)
            (.block 2 0 264)
            (.split 1
              (.block 1 0 276)
              (.block 0 1 276)
              (.block 1 0 276)))
          (.block 1 0 272)))
      (.split 3
        (.block 1 0 264)
        (.split 2
          (.block 1 0 268)
          (.split 0
            (.block 1 0 268)
            (.block 1 0 268)
            (.block 1 0 268))
          (.block 1 0 264))
        (.split 2
          (.block 1 0 260)
          (.block 1 0 260)
          (.block 1 0 256))))
    (.split 4
      (.split 3
        (.split 2
          (.block 2 0 260)
          (.block 2 1 160)
          (.split 0
            (.block 2 0 273)
            (.block 0 1 288)
            (.block 0 2 273)))
        (.split 2
          (.block 2 0 272)
          (.block 0 1 276)
          (.split 0
            (.block 0 1 288)
            (.block 0 1 288)
            (.block 0 1 280)))
        (.split 2
          (.split 0
            (.block 2 0 273)
            (.block 2 0 260)
            (.block 2 0 273))
          (.split 0
            (.block 0 1 261)
            (.block 0 1 261)
            (.block 0 1 288))
          (.split 0
            (.split 1
              (.block 1 0 274)
              (.block 0 1 275)
              (.block 0 2 275))
            (.block 0 1 273)
            (.block 0 2 273))))
      (.split 3
        (.split 2
          (.block 2 0 264)
          (.block 0 1 276)
          (.split 0
            (.block 0 1 288)
            (.block 0 1 288)
            (.block 0 1 280)))
        (.split 2
          (.block 2 1 152)
          (.block 0 1 276)
          (.block 0 1 280))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 261)
            (.block 0 1 288))
          (.block 0 1 288)
          (.split 0
            (.block 0 1 273)
            (.block 0 1 273)
            (.block 0 1 272))))
      (.split 3
        (.split 2
          (.split 0
            (.block 2 0 273)
            (.block 0 1 261)
            (.block 2 0 273))
          (.block 0 1 268)
          (.split 0
            (.split 1
              (.block 0 2 275)
              (.block 0 1 267)
              (.block 0 2 275))
            (.block 0 1 265)
            (.block 0 2 273)))
        (.split 2
          (.split 0
            (.block 2 0 260)
            (.block 0 1 261)
            (.block 0 1 268))
          (.block 0 1 268)
          (.split 0
            (.block 0 1 265)
            (.block 0 1 265)
            (.block 0 1 264)))
        (.split 2
          (.split 0
            (.block 2 0 273)
            (.block 0 1 288)
            (.block 0 2 273))
          (.block 0 1 260)
          (.block 0 2 280))))
    (.split 4
      (.split 3
        (.split 2
          (.block 1 0 264)
          (.block 1 0 264)
          (.block 1 0 264))
        (.split 2
          (.block 1 0 264)
          (.split 0
            (.split 1
              (.block 1 0 272)
              (.block 0 1 275)
              (.block 0 2 275))
            (.block 0 1 273)
            (.block 0 1 280))
          (.block 0 2 288))
        (.split 2
          (.block 1 0 260)
          (.split 0
            (.block 0 2 288)
            (.block 0 1 260)
            (.block 0 2 288))
          (.block 0 2 276)))
      (.split 3
        (.split 2
          (.split 0
            (.block 1 0 261)
            (.block 2 0 288)
            (.block 0 2 261))
          (.split 0
            (.split 1
              (.block 0 1 275)
              (.block 0 1 275)
              (.block 0 1 273))
            (.block 0 1 273)
            (.block 0 1 280))
          (.block 0 2 268))
        (.split 2
          (.split 0
            (.block 2 0 288)
            (.block 0 1 273)
            (.block 0 2 288))
          (.block 0 1 280)
          (.block 0 2 260))
        (.split 2
          (.split 0
            (.block 1 2 152)
            (.block 0 2 268)
            (.block 0 2 261))
          (.split 0
            (.block 0 1 260)
            (.block 0 1 260)
            (.block 0 1 272))
          (.block 0 2 268)))
      (.split 3
        (.split 2
          (.block 1 0 256)
          (.block 1 2 148)
          (.block 0 2 276))
        (.split 2
          (.block 1 2 152)
          (.split 0
            (.block 0 1 260)
            (.block 0 1 260)
            (.block 0 1 264))
          (.block 0 2 288))
        (.block 1 2 152)))

theorem checked012 : certificate012.check (Function.update (Function.update (Function.update (fun _ : Fin 9 => (none : Option (Fin 3))) 8 (some 0)) 7 (some 1)) 6 (some 2)) = true := by
  decide +kernel
