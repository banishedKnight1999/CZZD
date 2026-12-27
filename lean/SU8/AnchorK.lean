import SU8.AnchorData
import SU8.ResidueData

/-! Evaluation certificate for the bivariate determinant (4.1)
and the degree-nine minors following (4.2). -/
namespace SU8.AnchorK
open Matrix SU8 SU8.Anchor SU8.Residue SU8.Residue.Code
open SU8.ResidueData
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def V : Mat 8 := (247 : K) • AnchorData.X

theorem from_reflections : V = anchor 469 := by
  rw [V,AnchorData.X_reflections,smul_smul,show (247:K)*192 = 1 by decide +kernel,one_smul]

def l (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
def h (i : Fin 4) : Fin 8 := ⟨i.val+4, by omega⟩

def block (A : Mat 8) (x y : K) : Mat 4 := Matrix.of fun i j =>
  A (l i) (l j) + x * A (l i) (h j) +
  y * (A (h i) (l j) + x * A (h i) (h j))

def peval (F : Mat 5) (x y : K) : K :=
  (List.ofFn fun i => y ^ i.val *
    (List.ofFn fun j => F i j * x ^ j.val).sum).sum

theorem peval_sum (F : Mat 5) (x y : K) :
    peval F x y = ∑ i, y ^ i.val * ∑ j, F i j * x ^ j.val := by
  simp only [peval,List.sum_ofFn]

def sd (F : Mat 5) (z : K) (first : Bool) (j : Fin 5) : K :=
  if first then (F 0 j + F 4 j) * (z^2 + 2) + (F 3 j - F 1 j) * z + 2 * F 2 j
  else (F 4 j - F 0 j) * z + F 1 j + F 3 j

def minor (F : Mat 5) (z : K) (removeZero : Bool) : Mat 6 :=
  Matrix.of fun i j =>
    let d := i.val % 3
    let e := j.val + (if removeZero then 1 else 0)
    if hh : d ≤ e ∧ e-d < 5 then sd F z (decide (i.val < 3)) ⟨e-d,hh.2⟩ else 0

theorem at_nat (a : List ℕ) (z : ℕ) :
    (L a).value.eval (z:K) = (run z a : K) := by
  change ((series a).map (Nat.castRingHom K)).eval ((Nat.castRingHom K) z) = _
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,run_eval]
  rfl

def coeffs : Mat 5 := fromRows _
  [[929,873,498,267,786],
    [984,231,800,809,9],
    [850,950,883,194,159],
    [261,642,42,652,732],
    [349,456,196,557,206]]

private def f00L : Mat 4 := fromRows _
  [[1,0,0,0],
    [556,1,0,0],
    [54,767,1,0],
    [86,769,363,1]]

private def f00U : Mat 4 := fromRows _
  [[124,405,677,196],
    [0,743,186,177],
    [0,0,899,279],
    [0,0,0,912]]

private theorem f00 : (block V 0 0).det = peval coeffs 0 0 :=
  check_lu (block V 0 0) f00L f00U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f01L : Mat 4 := fromRows _
  [[1,0,0,0],
    [336,1,0,0],
    [476,457,1,0],
    [27,604,73,1]]

private def f01U : Mat 4 := fromRows _
  [[383,171,597,257],
    [0,98,879,111],
    [0,0,588,516],
    [0,0,0,309]]

private theorem f01 : (block V 0 1).det = peval coeffs 0 1 :=
  check_lu (block V 0 1) f01L f01U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f02L : Mat 4 := fromRows _
  [[1,0,0,0],
    [743,1,0,0],
    [1007,886,1,0],
    [792,110,11,1]]

private def f02U : Mat 4 := fromRows _
  [[642,946,517,318],
    [0,570,408,38],
    [0,0,937,2],
    [0,0,0,269]]

private theorem f02 : (block V 0 2).det = peval coeffs 0 2 :=
  check_lu (block V 0 2) f02L f02U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f03L : Mat 4 := fromRows _
  [[1,0,0,0],
    [318,1,0,0],
    [217,10,1,0],
    [13,710,230,1]]

private def f03U : Mat 4 := fromRows _
  [[901,712,437,379],
    [0,918,825,272],
    [0,0,843,249],
    [0,0,0,81]]

private theorem f03 : (block V 0 3).det = peval coeffs 0 3 :=
  check_lu (block V 0 3) f03L f03U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f04L : Mat 4 := fromRows _
  [[1,0,0,0],
    [509,1,0,0],
    [667,45,1,0],
    [610,347,119,1]]

private def f04U : Mat 4 := fromRows _
  [[151,478,357,440],
    [0,310,895,269],
    [0,0,920,308],
    [0,0,0,361]]

private theorem f04 : (block V 0 4).det = peval coeffs 0 4 :=
  check_lu (block V 0 4) f04L f04U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f10L : Mat 4 := fromRows _
  [[1,0,0,0],
    [274,1,0,0],
    [783,234,1,0],
    [813,258,854,1]]

private def f10U : Mat 4 := fromRows _
  [[403,391,251,358],
    [0,652,143,693],
    [0,0,504,1008],
    [0,0,0,338]]

private theorem f10 : (block V 1 0).det = peval coeffs 1 0 :=
  check_lu (block V 1 0) f10L f10U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f11L : Mat 4 := fromRows _
  [[1,0,0,0],
    [20,1,0,0],
    [1004,89,1,0],
    [889,840,370,1]]

private def f11U : Mat 4 := fromRows _
  [[68,513,619,716],
    [0,687,97,310],
    [0,0,617,718],
    [0,0,0,920]]

private theorem f11 : (block V 1 1).det = peval coeffs 1 1 :=
  check_lu (block V 1 1) f11L f11U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f12L : Mat 4 := fromRows _
  [[1,0,0,0],
    [940,1,0,0],
    [712,122,1,0],
    [574,747,1003,1]]

private def f12U : Mat 4 := fromRows _
  [[742,635,987,65],
    [0,301,933,545],
    [0,0,475,729],
    [0,0,0,989]]

private theorem f12 : (block V 1 2).det = peval coeffs 1 2 :=
  check_lu (block V 1 2) f12L f12U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f13L : Mat 4 := fromRows _
  [[1,0,0,0],
    [169,1,0,0],
    [926,338,1,0],
    [328,534,422,1]]

private def f13U : Mat 4 := fromRows _
  [[407,757,346,423],
    [0,108,545,849],
    [0,0,312,867],
    [0,0,0,653]]

private theorem f13 : (block V 1 3).det = peval coeffs 1 3 :=
  check_lu (block V 1 3) f13L f13U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f14L : Mat 4 := fromRows _
  [[1,0,0,0],
    [884,1,0,0],
    [721,506,1,0],
    [988,123,892,1]]

private def f14U : Mat 4 := fromRows _
  [[72,879,714,781],
    [0,826,10,41],
    [0,0,862,813],
    [0,0,0,601]]

private theorem f14 : (block V 1 4).det = peval coeffs 1 4 :=
  check_lu (block V 1 4) f14L f14U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f20L : Mat 4 := fromRows _
  [[1,0,0,0],
    [131,1,0,0],
    [90,823,1,0],
    [670,427,109,1]]

private def f20U : Mat 4 := fromRows _
  [[682,377,834,520],
    [0,802,87,117],
    [0,0,21,936],
    [0,0,0,494]]

private theorem f20 : (block V 2 0).det = peval coeffs 2 0 :=
  check_lu (block V 2 0) f20L f20U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f21L : Mat 4 := fromRows _
  [[1,0,0,0],
    [126,1,0,0],
    [316,565,1,0],
    [255,716,27,1]]

private def f21U : Mat 4 := fromRows _
  [[762,855,641,166],
    [0,897,12,583],
    [0,0,395,548],
    [0,0,0,978]]

private theorem f21 : (block V 2 1).det = peval coeffs 2 1 :=
  check_lu (block V 2 1) f21L f21U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f22L : Mat 4 := fromRows _
  [[1,0,0,0],
    [86,1,0,0],
    [106,559,1,0],
    [971,894,987,1]]

private def f22U : Mat 4 := fromRows _
  [[842,324,448,821],
    [0,968,570,10],
    [0,0,499,448],
    [0,0,0,1008]]

private theorem f22 : (block V 2 2).det = peval coeffs 2 2 :=
  check_lu (block V 2 2) f22L f22U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f23L : Mat 4 := fromRows _
  [[1,0,0,0],
    [158,1,0,0],
    [484,904,1,0],
    [893,366,766,1]]

private def f23U : Mat 4 := fromRows _
  [[922,802,255,467],
    [0,914,515,542],
    [0,0,108,878],
    [0,0,0,595]]

private theorem f23 : (block V 2 3).det = peval coeffs 2 3 :=
  check_lu (block V 2 3) f23L f23U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f24L : Mat 4 := fromRows _
  [[1,0,0,0],
    [146,1,0,0],
    [421,255,1,0],
    [906,532,982,1]]

private def f24U : Mat 4 := fromRows _
  [[1002,271,62,113],
    [0,197,163,1002],
    [0,0,259,349],
    [0,0,0,503]]

private theorem f24 : (block V 2 4).det = peval coeffs 2 4 :=
  check_lu (block V 2 4) f24L f24U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f30L : Mat 4 := fromRows _
  [[1,0,0,0],
    [722,1,0,0],
    [548,91,1,0],
    [252,321,890,1]]

private def f30U : Mat 4 := fromRows _
  [[961,363,408,682],
    [0,918,485,344],
    [0,0,982,534],
    [0,0,0,890]]

private theorem f30 : (block V 3 0).det = peval coeffs 3 0 :=
  check_lu (block V 3 0) f30L f30U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f31L : Mat 4 := fromRows _
  [[1,0,0,0],
    [957,1,0,0],
    [805,431,1,0],
    [996,930,774,1]]

private def f31U : Mat 4 := fromRows _
  [[447,188,663,625],
    [0,157,926,328],
    [0,0,121,731],
    [0,0,0,445]]

private theorem f31 : (block V 3 1).det = peval coeffs 3 1 :=
  check_lu (block V 3 1) f31L f31U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f32L : Mat 4 := fromRows _
  [[1,0,0,0],
    [26,1,0,0],
    [959,390,1,0],
    [264,934,569,1]]

private def f32U : Mat 4 := fromRows _
  [[942,13,918,568],
    [0,949,418,243],
    [0,0,869,205],
    [0,0,0,81]]

private theorem f32 : (block V 3 2).det = peval coeffs 3 2 :=
  check_lu (block V 3 2) f32L f32U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f33L : Mat 4 := fromRows _
  [[1,0,0,0],
    [876,1,0,0],
    [257,113,1,0],
    [980,190,287,1]]

private def f33U : Mat 4 := fromRows _
  [[428,847,164,511],
    [0,737,7,1005],
    [0,0,703,793],
    [0,0,0,906]]

private theorem f33 : (block V 3 3).det = peval coeffs 3 3 :=
  check_lu (block V 3 3) f33L f33U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f34L : Mat 4 := fromRows _
  [[1,0,0,0],
    [670,1,0,0],
    [109,919,1,0],
    [740,217,296,1]]

private def f34U : Mat 4 := fromRows _
  [[923,672,419,454],
    [0,675,488,943],
    [0,0,841,75],
    [0,0,0,30]]

private theorem f34 : (block V 3 4).det = peval coeffs 3 4 :=
  check_lu (block V 3 4) f34L f34U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f40L : Mat 4 := fromRows _
  [[1,0,0,0],
    [593,1,0,0],
    [699,848,1,0],
    [123,397,335,1]]

private def f40U : Mat 4 := fromRows _
  [[231,349,991,844],
    [0,468,72,50],
    [0,0,195,459],
    [0,0,0,993]]

private theorem f40 : (block V 4 0).det = peval coeffs 4 0 :=
  check_lu (block V 4 0) f40L f40U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f41L : Mat 4 := fromRows _
  [[1,0,0,0],
    [755,1,0,0],
    [555,1004,1,0],
    [91,920,892,1]]

private def f41U : Mat 4 := fromRows _
  [[132,530,685,75],
    [0,701,887,810],
    [0,0,1001,716],
    [0,0,0,330]]

private theorem f41 : (block V 4 1).det = peval coeffs 4 1 :=
  check_lu (block V 4 1) f41L f41U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f42L : Mat 4 := fromRows _
  [[1,0,0,0],
    [880,1,0,0],
    [556,340,1,0],
    [876,936,1005,1]]

private def f42U : Mat 4 := fromRows _
  [[33,711,379,315],
    [0,885,852,41],
    [0,0,591,338],
    [0,0,0,131]]

private theorem f42 : (block V 4 2).det = peval coeffs 4 2 :=
  check_lu (block V 4 2) f42L f42U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f43L : Mat 4 := fromRows _
  [[1,0,0,0],
    [630,1,0,0],
    [554,975,1,0],
    [315,155,302,1]]

private def f43U : Mat 4 := fromRows _
  [[943,892,73,555],
    [0,736,765,83],
    [0,0,372,582],
    [0,0,0,780]]

private theorem f43 : (block V 4 3).det = peval coeffs 4 3 :=
  check_lu (block V 4 3) f43L f43U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f44L : Mat 4 := fromRows _
  [[1,0,0,0],
    [680,1,0,0],
    [958,143,1,0],
    [629,671,236,1]]

private def f44U : Mat 4 := fromRows _
  [[844,64,776,795],
    [0,248,316,687],
    [0,0,258,106],
    [0,0,0,419]]

private theorem f44 : (block V 4 4).det = peval coeffs 4 4 :=
  check_lu (block V 4 4) f44L f44U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem block_grid (i j : Fin 5) :
    (block V (i.val : K) (j.val : K)).det = peval coeffs (i.val : K) (j.val : K) := by
  fin_cases i <;> fin_cases j
  · exact f00
  · exact f01
  · exact f02
  · exact f03
  · exact f04
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f20
  · exact f21
  · exact f22
  · exact f23
  · exact f24
  · exact f30
  · exact f31
  · exact f32
  · exact f33
  · exact f34
  · exact f40
  · exact f41
  · exact f42
  · exact f43
  · exact f44
private def m0_0L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [445,1,0,0,0,0],
    [0,810,1,0,0,0],
    [367,410,294,1,0,0],
    [936,474,988,194,1,0],
    [0,502,696,513,431,1]]

private def m0_0U : Mat 6 := fromRows _
  [[522,127,18,284,0,0],
    [0,511,189,772,284,0],
    [0,0,800,387,30,284],
    [0,0,0,985,865,251],
    [0,0,0,0,636,657],
    [0,0,0,0,0,583]]

private theorem m0_0 : (minor coeffs 0 true).det = (run 0 M0 : K) :=
  check_lu (minor coeffs 0 true) m0_0L m0_0U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_1L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [487,1,0,0,0,0],
    [0,376,1,0,0,0],
    [862,473,571,1,0,0],
    [164,760,796,169,1,0],
    [0,570,260,472,926,1]]

private def m0_1U : Mat 6 := fromRows _
  [[244,63,685,990,0,0],
    [0,842,447,857,990,0],
    [0,0,675,711,766,990],
    [0,0,0,289,426,759],
    [0,0,0,0,829,870],
    [0,0,0,0,0,574]]

private theorem m0_1 : (minor coeffs 1 true).det = (run 1 M0 : K) :=
  check_lu (minor coeffs 1 true) m0_1L m0_1U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_2L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [759,1,0,0,0,0],
    [0,892,1,0,0,0],
    [65,636,979,1,0,0],
    [478,256,23,443,1,0],
    [0,369,485,22,664,1]]

private def m0_2U : Mat 6 := fromRows _
  [[606,378,982,653,0,0],
    [0,260,691,774,653,0],
    [0,0,733,126,699,653],
    [0,0,0,395,181,419],
    [0,0,0,0,511,155],
    [0,0,0,0,0,572]]

private theorem m0_2 : (minor coeffs 2 true).det = (run 2 M0 : K) :=
  check_lu (minor coeffs 2 true) m0_2L m0_2U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_3L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [683,1,0,0,0,0],
    [0,379,1,0,0,0],
    [1005,74,807,1,0,0],
    [235,389,962,490,1,0],
    [0,417,875,233,107,1]]

private def m0_3U : Mat 6 := fromRows _
  [[599,63,909,282,0,0],
    [0,957,760,13,282,0],
    [0,0,124,181,985,282],
    [0,0,0,414,518,460],
    [0,0,0,0,622,753],
    [0,0,0,0,0,388]]

private theorem m0_3 : (minor coeffs 3 true).det = (run 3 M0 : K) :=
  check_lu (minor coeffs 3 true) m0_3L m0_3U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_4L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [591,1,0,0,0,0],
    [0,711,1,0,0,0],
    [467,145,623,1,0,0],
    [54,496,148,926,1,0],
    [0,613,951,214,740,1]]

private def m0_4U : Mat 6 := fromRows _
  [[223,127,466,886,0,0],
    [0,841,178,511,886,0],
    [0,0,799,46,136,886],
    [0,0,0,532,710,954],
    [0,0,0,0,358,522],
    [0,0,0,0,0,197]]

private theorem m0_4 : (minor coeffs 4 true).det = (run 4 M0 : K) :=
  check_lu (minor coeffs 4 true) m0_4L m0_4U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_5L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [98,1,0,0,0,0],
    [0,110,1,0,0,0],
    [617,817,514,1,0,0],
    [527,9,487,831,1,0],
    [0,921,722,9,142,1]]

private def m0_5U : Mat 6 := fromRows _
  [[487,570,662,447,0,0],
    [0,122,270,243,447,0],
    [0,0,48,74,933,447],
    [0,0,0,65,781,294],
    [0,0,0,0,336,119],
    [0,0,0,0,0,641]]

private theorem m0_5 : (minor coeffs 5 true).det = (run 5 M0 : K) :=
  check_lu (minor coeffs 5 true) m0_5L m0_5U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_6L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [770,1,0,0,0,0],
    [0,318,1,0,0,0],
    [664,454,577,1,0,0],
    [636,706,258,251,1,0],
    [0,129,905,735,26,1]]

private def m0_6U : Mat 6 := fromRows _
  [[382,383,488,983,0,0],
    [0,100,980,328,983,0],
    [0,0,523,6,684,983],
    [0,0,0,384,556,876],
    [0,0,0,0,271,740],
    [0,0,0,0,0,424]]

private theorem m0_6 : (minor coeffs 6 true).det = (run 6 M0 : K) :=
  check_lu (minor coeffs 6 true) m0_6L m0_6U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_7L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [699,1,0,0,0,0],
    [0,120,1,0,0,0],
    [439,843,430,1,0,0],
    [568,897,218,286,1,0],
    [0,366,606,663,703,1]]

private def m0_7U : Mat 6 := fromRows _
  [[917,575,953,476,0,0],
    [0,574,368,190,476,0],
    [0,0,144,982,337,476],
    [0,0,0,379,700,147],
    [0,0,0,0,325,495],
    [0,0,0,0,0,358]]

private theorem m0_7 : (minor coeffs 7 true).det = (run 7 M0 : K) :=
  check_lu (minor coeffs 7 true) m0_7L m0_7U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_8L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [212,1,0,0,0,0],
    [0,841,1,0,0,0],
    [853,231,870,1,0,0],
    [295,931,94,756,1,0],
    [0,661,161,710,351,1]]

private def m0_8U : Mat 6 := fromRows _
  [[74,137,39,944,0,0],
    [0,291,950,702,944,0],
    [0,0,252,20,218,944],
    [0,0,0,127,921,46],
    [0,0,0,0,743,595],
    [0,0,0,0,0,158]]

private theorem m0_8 : (minor coeffs 8 true).det = (run 8 M0 : K) :=
  check_lu (minor coeffs 8 true) m0_8L m0_8U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m0_9L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [662,1,0,0,0,0],
    [0,378,1,0,0,0],
    [914,127,515,1,0,0],
    [242,447,874,297,1,0],
    [0,379,506,578,680,1]]

private def m0_9U : Mat 6 := fromRows _
  [[880,78,773,369,0,0],
    [0,703,924,673,369,0],
    [0,0,722,961,533,369],
    [0,0,0,95,513,666],
    [0,0,0,0,404,336],
    [0,0,0,0,0,561]]

private theorem m0_9 : (minor coeffs 9 true).det = (run 9 M0 : K) :=
  check_lu (minor coeffs 9 true) m0_9L m0_9U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem grid_M0 (i : Fin 10) :
    (minor coeffs (i.val : K) true).det = (L M0).value.eval (i.val : K) := by
  rw [at_nat]
  fin_cases i
  · exact m0_0
  · exact m0_1
  · exact m0_2
  · exact m0_3
  · exact m0_4
  · exact m0_5
  · exact m0_6
  · exact m0_7
  · exact m0_8
  · exact m0_9
private def m6_0L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [900,1001,870,1,0,0],
    [0,900,1001,734,1,0],
    [0,0,900,652,615,1]]

private def m6_0U : Mat 6 := fromRows _
  [[220,522,127,18,284,0],
    [0,220,522,127,18,284],
    [0,0,220,522,127,18],
    [0,0,0,313,53,738],
    [0,0,0,0,852,703],
    [0,0,0,0,0,20]]

private theorem m6_0 : (minor coeffs 0 false).det = (run 0 M6 : K) :=
  check_lu (minor coeffs 0 false) m6_0L m6_0U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_1L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [769,110,272,1,0,0],
    [0,769,110,360,1,0],
    [0,0,769,383,438,1]]

private def m6_1U : Mat 6 := fromRows _
  [[775,244,63,685,990,0],
    [0,775,244,63,685,990],
    [0,0,775,244,63,685],
    [0,0,0,25,988,417],
    [0,0,0,0,296,183],
    [0,0,0,0,0,952]]

private theorem m6_1 : (minor coeffs 1 false).det = (run 1 M6 : K) :=
  check_lu (minor coeffs 1 false) m6_1L m6_1U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_2L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [773,358,998,1,0,0],
    [0,773,358,708,1,0],
    [0,0,773,440,13,1]]

private def m6_2U : Mat 6 := fromRows _
  [[859,606,378,982,653,0],
    [0,859,606,378,982,653],
    [0,0,859,606,378,982],
    [0,0,0,199,19,17],
    [0,0,0,0,261,978],
    [0,0,0,0,0,700]]

private theorem m6_2 : (minor coeffs 2 false).det = (run 2 M6 : K) :=
  check_lu (minor coeffs 2 false) m6_2L m6_2U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_3L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [869,241,540,1,0,0],
    [0,869,241,237,1,0],
    [0,0,869,941,65,1]]

private def m6_3U : Mat 6 := fromRows _
  [[472,599,63,909,282,0],
    [0,472,599,63,909,282],
    [0,0,472,599,63,909],
    [0,0,0,820,309,164],
    [0,0,0,0,815,506],
    [0,0,0,0,0,899]]

private theorem m6_3 : (minor coeffs 3 false).det = (run 3 M6 : K) :=
  check_lu (minor coeffs 3 false) m6_3L m6_3U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_4L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [753,160,877,1,0,0],
    [0,753,160,151,1,0],
    [0,0,753,31,245,1]]

private def m6_4U : Mat 6 := fromRows _
  [[623,223,127,466,886,0],
    [0,623,223,127,466,886],
    [0,0,623,223,127,466],
    [0,0,0,872,956,472],
    [0,0,0,0,628,703],
    [0,0,0,0,0,635]]

private theorem m6_4 : (minor coeffs 4 false).det = (run 4 M6 : K) :=
  check_lu (minor coeffs 4 false) m6_4L m6_4U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_5L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [201,622,598,1,0,0],
    [0,201,622,398,1,0],
    [0,0,201,198,426,1]]

private def m6_5U : Mat 6 := fromRows _
  [[303,487,570,662,447,0],
    [0,303,487,570,662,447],
    [0,0,303,487,570,662],
    [0,0,0,4,912,102],
    [0,0,0,0,902,494],
    [0,0,0,0,0,431]]

private theorem m6_5 : (minor coeffs 5 false).det = (run 5 M6 : K) :=
  check_lu (minor coeffs 5 false) m6_5L m6_5U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_6L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [48,808,56,1,0,0],
    [0,48,808,303,1,0],
    [0,0,48,480,519,1]]

private def m6_6U : Mat 6 := fromRows _
  [[521,382,383,488,983,0],
    [0,521,382,383,488,983],
    [0,0,521,382,383,488],
    [0,0,0,53,483,743],
    [0,0,0,0,212,620],
    [0,0,0,0,0,594]]

private theorem m6_6 : (minor coeffs 6 false).det = (run 6 M6 : K) :=
  check_lu (minor coeffs 6 false) m6_6L m6_6U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_7L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [558,583,843,1,0,0],
    [0,558,583,597,1,0],
    [0,0,558,596,308,1]]

private def m6_7U : Mat 6 := fromRows _
  [[268,917,575,953,476,0],
    [0,268,917,575,953,476],
    [0,0,268,917,575,953],
    [0,0,0,59,431,761],
    [0,0,0,0,184,569],
    [0,0,0,0,0,232]]

private theorem m6_7 : (minor coeffs 7 false).det = (run 7 M6 : K) :=
  check_lu (minor coeffs 7 false) m6_7L m6_7U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_8L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [939,961,665,1,0,0],
    [0,939,961,675,1,0],
    [0,0,939,892,359,1]]

private def m6_8U : Mat 6 := fromRows _
  [[553,74,137,39,944,0],
    [0,553,74,137,39,944],
    [0,0,553,74,137,39],
    [0,0,0,201,191,206],
    [0,0,0,0,197,678],
    [0,0,0,0,0,110]]

private theorem m6_8 : (minor coeffs 8 false).det = (run 8 M6 : K) :=
  check_lu (minor coeffs 8 false) m6_8L m6_8U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def m6_9L : Mat 6 := fromRows _
  [[1,0,0,0,0,0],
    [0,1,0,0,0,0],
    [0,0,1,0,0,0],
    [671,261,21,1,0,0],
    [0,671,261,326,1,0],
    [0,0,671,304,756,1]]

private def m6_9U : Mat 6 := fromRows _
  [[367,880,78,773,369,0],
    [0,367,880,78,773,369],
    [0,0,367,880,78,773],
    [0,0,0,491,599,466],
    [0,0,0,0,272,662],
    [0,0,0,0,0,575]]

private theorem m6_9 : (minor coeffs 9 false).det = (run 9 M6 : K) :=
  check_lu (minor coeffs 9 false) m6_9L m6_9U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem grid_M6 (i : Fin 10) :
    (minor coeffs (i.val : K) false).det = (L M6).value.eval (i.val : K) := by
  rw [at_nat]
  fin_cases i
  · exact m6_0
  · exact m6_1
  · exact m6_2
  · exact m6_3
  · exact m6_4
  · exact m6_5
  · exact m6_6
  · exact m6_7
  · exact m6_8
  · exact m6_9
end SU8.AnchorK
