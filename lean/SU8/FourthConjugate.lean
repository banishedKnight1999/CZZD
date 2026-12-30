import SU8.FourthTable

/-! Determinants for the conjugate quartic. -/
open SU8.AnchorK SU8.Residue SU8.Residue.Code SU8.ResidueData SU8.Elimination
namespace SU8.FourthTable
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private def f00L : Mat 4 := fromRows _
  [[1,0,0,0],
    [838,1,0,0],
    [568,627,1,0],
    [297,629,879,1]]

private def f00U : Mat 4 := fromRows _
  [[382,192,746,917],
    [0,936,548,639],
    [0,0,117,290],
    [0,0,0,904]]

private theorem f00 : (block AnchorData.Y 0 0).det = peval minus 0 0 :=
  check_lu (block AnchorData.Y 0 0) f00L f00U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f01L : Mat 4 := fromRows _
  [[1,0,0,0],
    [900,1,0,0],
    [147,572,1,0],
    [519,352,940,1]]

private def f01U : Mat 4 := fromRows _
  [[716,51,169,873],
    [0,791,869,130],
    [0,0,584,601],
    [0,0,0,72]]

private theorem f01 : (block AnchorData.Y 0 1).det = peval minus 0 1 :=
  check_lu (block AnchorData.Y 0 1) f01L f01U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f02L : Mat 4 := fromRows _
  [[1,0,0,0],
    [321,1,0,0],
    [482,145,1,0],
    [594,317,17,1]]

private def f02U : Mat 4 := fromRows _
  [[41,919,601,829],
    [0,800,902,687],
    [0,0,355,646],
    [0,0,0,189]]

private theorem f02 : (block AnchorData.Y 0 2).det = peval minus 0 2 :=
  check_lu (block AnchorData.Y 0 2) f02L f02U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f03L : Mat 4 := fromRows _
  [[1,0,0,0],
    [281,1,0,0],
    [5,1007,1,0],
    [939,453,835,1]]

private def f03U : Mat 4 := fromRows _
  [[375,778,24,785],
    [0,382,908,398],
    [0,0,1002,183],
    [0,0,0,853]]

private theorem f03 : (block AnchorData.Y 0 3).det = peval minus 0 3 :=
  check_lu (block AnchorData.Y 0 3) f03L f03U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f04L : Mat 4 := fromRows _
  [[1,0,0,0],
    [421,1,0,0],
    [161,566,1,0],
    [236,296,284,1]]

private def f04U : Mat 4 := fromRows _
  [[709,637,456,741],
    [0,149,817,433],
    [0,0,497,56],
    [0,0,0,991]]

private theorem f04 : (block AnchorData.Y 0 4).det = peval minus 0 4 :=
  check_lu (block AnchorData.Y 0 4) f04L f04U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f10L : Mat 4 := fromRows _
  [[1,0,0,0],
    [374,1,0,0],
    [667,774,1,0],
    [842,78,494,1]]

private def f10U : Mat 4 := fromRows _
  [[731,578,292,523],
    [0,647,373,425],
    [0,0,381,762],
    [0,0,0,748]]

private theorem f10 : (block AnchorData.Y 1 0).det = peval minus 1 0 :=
  check_lu (block AnchorData.Y 1 0) f10L f10U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f11L : Mat 4 := fromRows _
  [[1,0,0,0],
    [570,1,0,0],
    [362,918,1,0],
    [298,840,178,1]]

private def f11U : Mat 4 := fromRows _
  [[604,490,318,37],
    [0,270,789,480],
    [0,0,729,259],
    [0,0,0,875]]

private theorem f11 : (block AnchorData.Y 1 1).det = peval minus 1 1 :=
  check_lu (block AnchorData.Y 1 1) f11L f11U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f12L : Mat 4 := fromRows _
  [[1,0,0,0],
    [460,1,0,0],
    [214,930,1,0],
    [871,128,249,1]]

private def f12U : Mat 4 := fromRows _
  [[477,402,344,560],
    [0,1006,422,176],
    [0,0,864,999],
    [0,0,0,813]]

private theorem f12 : (block AnchorData.Y 1 2).det = peval minus 1 2 :=
  check_lu (block AnchorData.Y 1 2) f12L f12U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f13L : Mat 4 := fromRows _
  [[1,0,0,0],
    [299,1,0,0],
    [933,310,1,0],
    [453,777,410,1]]

private def f13U : Mat 4 := fromRows _
  [[350,314,370,74],
    [0,414,429,653],
    [0,0,971,677],
    [0,0,0,895]]

private theorem f13 : (block AnchorData.Y 1 3).det = peval minus 1 3 :=
  check_lu (block AnchorData.Y 1 3) f13L f13U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f14L : Mat 4 := fromRows _
  [[1,0,0,0],
    [208,1,0,0],
    [462,962,1,0],
    [129,326,899,1]]

private def f14U : Mat 4 := fromRows _
  [[223,226,396,597],
    [0,62,259,612],
    [0,0,770,621],
    [0,0,0,693]]

private theorem f14 : (block AnchorData.Y 1 4).det = peval minus 1 4 :=
  check_lu (block AnchorData.Y 1 4) f14L f14U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f20L : Mat 4 := fromRows _
  [[1,0,0,0],
    [464,1,0,0],
    [887,420,1,0],
    [932,30,86,1]]

private def f20U : Mat 4 := fromRows _
  [[71,964,847,129],
    [0,76,595,10],
    [0,0,210,867],
    [0,0,0,61]]

private theorem f20 : (block AnchorData.Y 2 0).det = peval minus 2 0 :=
  check_lu (block AnchorData.Y 2 0) f20L f20U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f21L : Mat 4 := fromRows _
  [[1,0,0,0],
    [705,1,0,0],
    [962,852,1,0],
    [526,500,807,1]]

private def f21U : Mat 4 := fromRows _
  [[492,929,467,210],
    [0,782,956,207],
    [0,0,987,1003],
    [0,0,0,561]]

private theorem f21 : (block AnchorData.Y 2 1).det = peval minus 2 1 :=
  check_lu (block AnchorData.Y 2 1) f21L f21U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f22L : Mat 4 := fromRows _
  [[1,0,0,0],
    [264,1,0,0],
    [875,629,1,0],
    [553,886,28,1]]

private def f22U : Mat 4 := fromRows _
  [[913,894,87,291],
    [0,468,642,402],
    [0,0,822,631],
    [0,0,0,216]]

private theorem f22 : (block AnchorData.Y 2 2).det = peval minus 2 2 :=
  check_lu (block AnchorData.Y 2 2) f22L f22U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f23L : Mat 4 := fromRows _
  [[1,0,0,0],
    [475,1,0,0],
    [141,908,1,0],
    [746,735,245,1]]

private def f23U : Mat 4 := fromRows _
  [[325,859,716,372],
    [0,490,491,16],
    [0,0,580,785],
    [0,0,0,307]]

private theorem f23 : (block AnchorData.Y 2 3).det = peval minus 2 3 :=
  check_lu (block AnchorData.Y 2 3) f23L f23U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f24L : Mat 4 := fromRows _
  [[1,0,0,0],
    [529,1,0,0],
    [790,472,1,0],
    [475,501,531,1]]

private def f24U : Mat 4 := fromRows _
  [[746,824,336,453],
    [0,363,553,245],
    [0,0,733,457],
    [0,0,0,601]]

private theorem f24 : (block AnchorData.Y 2 4).det = peval minus 2 4 :=
  check_lu (block AnchorData.Y 2 4) f24L f24U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f30L : Mat 4 := fromRows _
  [[1,0,0,0],
    [981,1,0,0],
    [357,540,1,0],
    [440,746,51,1]]

private def f30U : Mat 4 := fromRows _
  [[420,341,393,744],
    [0,344,491,32],
    [0,0,583,992],
    [0,0,0,481]]

private theorem f30 : (block AnchorData.Y 3 0).det = peval minus 3 0 :=
  check_lu (block AnchorData.Y 3 0) f30L f30U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f31L : Mat 4 := fromRows _
  [[1,0,0,0],
    [123,1,0,0],
    [57,416,1,0],
    [283,163,508,1]]

private def f31U : Mat 4 := fromRows _
  [[380,359,616,383],
    [0,925,983,810],
    [0,0,213,176],
    [0,0,0,649]]

private theorem f31 : (block AnchorData.Y 3 1).det = peval minus 3 1 :=
  check_lu (block AnchorData.Y 3 1) f31L f31U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f32L : Mat 4 := fromRows _
  [[1,0,0,0],
    [725,1,0,0],
    [458,707,1,0],
    [920,998,932,1]]

private def f32U : Mat 4 := fromRows _
  [[340,377,839,22],
    [0,600,709,797],
    [0,0,557,750],
    [0,0,0,206]]

private theorem f32 : (block AnchorData.Y 3 2).det = peval minus 3 2 :=
  check_lu (block AnchorData.Y 3 2) f32L f32U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f33L : Mat 4 := fromRows _
  [[1,0,0,0],
    [344,1,0,0],
    [226,515,1,0],
    [247,737,464,1]]

private def f33U : Mat 4 := fromRows _
  [[300,395,53,670],
    [0,621,977,282],
    [0,0,533,601],
    [0,0,0,788]]

private theorem f33 : (block AnchorData.Y 3 3).det = peval minus 3 3 :=
  check_lu (block AnchorData.Y 3 3) f33L f33U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f34L : Mat 4 := fromRows _
  [[1,0,0,0],
    [1,1,0,0],
    [854,408,1,0],
    [764,143,934,1]]

private def f34U : Mat 4 := fromRows _
  [[260,413,276,309],
    [0,682,252,508],
    [0,0,458,70],
    [0,0,0,202]]

private theorem f34 : (block AnchorData.Y 3 4).det = peval minus 3 4 :=
  check_lu (block AnchorData.Y 3 4) f34L f34U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f40L : Mat 4 := fromRows _
  [[1,0,0,0],
    [168,1,0,0],
    [724,231,1,0],
    [636,921,154,1]]

private def f40U : Mat 4 := fromRows _
  [[769,727,948,350],
    [0,331,228,165],
    [0,0,918,360],
    [0,0,0,861]]

private theorem f40 : (block AnchorData.Y 4 0).det = peval minus 4 0 :=
  check_lu (block AnchorData.Y 4 0) f40L f40U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f41L : Mat 4 := fromRows _
  [[1,0,0,0],
    [681,1,0,0],
    [519,745,1,0],
    [620,201,921,1]]

private def f41U : Mat 4 := fromRows _
  [[268,798,765,556],
    [0,899,574,797],
    [0,0,807,69],
    [0,0,0,860]]

private theorem f41 : (block AnchorData.Y 4 1).det = peval minus 4 1 :=
  check_lu (block AnchorData.Y 4 1) f41L f41U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f42L : Mat 4 := fromRows _
  [[1,0,0,0],
    [824,1,0,0],
    [572,32,1,0],
    [885,420,52,1]]

private def f42U : Mat 4 := fromRows _
  [[776,869,582,762],
    [0,928,418,374],
    [0,0,695,954],
    [0,0,0,276]]

private theorem f42 : (block AnchorData.Y 4 2).det = peval minus 4 2 :=
  check_lu (block AnchorData.Y 4 2) f42L f42U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f43L : Mat 4 := fromRows _
  [[1,0,0,0],
    [923,1,0,0],
    [143,795,1,0],
    [758,953,821,1]]

private def f43U : Mat 4 := fromRows _
  [[275,940,399,968],
    [0,822,535,780],
    [0,0,577,283],
    [0,0,0,523]]

private theorem f43 : (block AnchorData.Y 4 3).det = peval minus 4 3 :=
  check_lu (block AnchorData.Y 4 3) f43L f43U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

private def f44L : Mat 4 := fromRows _
  [[1,0,0,0],
    [592,1,0,0],
    [232,574,1,0],
    [194,914,282,1]]

private def f44U : Mat 4 := fromRows _
  [[783,2,216,165],
    [0,635,614,69],
    [0,0,469,104],
    [0,0,0,634]]

private theorem f44 : (block AnchorData.Y 4 4).det = peval minus 4 4 :=
  check_lu (block AnchorData.Y 4 4) f44L f44U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)

theorem conjugate_grid (i j : Fin 5) :
    (block AnchorData.Y (i.val : K) (j.val : K)).det = peval minus (i.val : K) (j.val : K) := by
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

end SU8.FourthTable
