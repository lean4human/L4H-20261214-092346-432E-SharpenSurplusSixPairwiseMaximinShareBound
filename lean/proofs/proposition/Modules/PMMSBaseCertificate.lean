import PMMSCertificate000
import PMMSCertificate001
import PMMSCertificate002
import PMMSCertificate010
import PMMSCertificate011
import PMMSCertificate012
import PMMSCertificate020
import PMMSCertificate021
import PMMSCertificate022
import PMMSCertificate100
import PMMSCertificate101
import PMMSCertificate102
import PMMSCertificate110
import PMMSCertificate111
import PMMSCertificate112
import PMMSCertificate120
import PMMSCertificate121
import PMMSCertificate122
import PMMSCertificate200
import PMMSCertificate201
import PMMSCertificate202
import PMMSCertificate210
import PMMSCertificate211
import PMMSCertificate212
import PMMSCertificate220
import PMMSCertificate221
import PMMSCertificate222

private def pmmsFullCertificate : PMMSCertificate :=
  .split 8
    (.split 7
      (.split 6 certificate000 certificate001 certificate002)
      (.split 6 certificate010 certificate011 certificate012)
      (.split 6 certificate020 certificate021 certificate022))
    (.split 7
      (.split 6 certificate100 certificate101 certificate102)
      (.split 6 certificate110 certificate111 certificate112)
      (.split 6 certificate120 certificate121 certificate122))
    (.split 7
      (.split 6 certificate200 certificate201 certificate202)
      (.split 6 certificate210 certificate211 certificate212)
      (.split 6 certificate220 certificate221 certificate222))

private theorem andTrue {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  simp [ha, hb]

theorem pmmsBaseUpper (a : Fin 9 → Fin 3) :
    ∃ i j : Fin 3, ∃ s t : Finset (Fin 9),
      i ≠ j ∧ Disjoint s t ∧ s ⊆ pmmsBundle a i ∪ pmmsBundle a j ∧
      t ⊆ pmmsBundle a i ∪ pmmsBundle a j ∧
      0 < min (pmmsValue i s) (pmmsValue i t) ∧
      16905586281872770 * pmmsValue i (pmmsBundle a i) ≤ 16686127597476857 * min (pmmsValue i s) (pmmsValue i t) := by
  apply pmmsFullCertificate.sound a (fun _ => none) (by simp)
  exact (andTrue (andTrue (andTrue checked000 (andTrue checked001 checked002)) (andTrue (andTrue checked010 (andTrue checked011 checked012)) (andTrue checked020 (andTrue checked021 checked022)))) (andTrue (andTrue (andTrue checked100 (andTrue checked101 checked102)) (andTrue (andTrue checked110 (andTrue checked111 checked112)) (andTrue checked120 (andTrue checked121 checked122)))) (andTrue (andTrue checked200 (andTrue checked201 checked202)) (andTrue (andTrue checked210 (andTrue checked211 checked212)) (andTrue checked220 (andTrue checked221 checked222))))))
