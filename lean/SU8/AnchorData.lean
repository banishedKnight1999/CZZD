import SU8.Anchor

/-! Explicit anchor and 256 sign choices. The inverse-transpose argument
checks all 256 conjugate charts as well. -/
namespace SU8.AnchorData
open Matrix SU8 SU8.Anchor SU8.Residue
open scoped Matrix
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def X : Mat 8 := fromRows _
  [[601,67,832,299,91,339,946,834],
    [177,306,867,446,748,16,180,101],
    [166,774,382,324,846,66,686,103],
    [227,665,310,359,356,870,529,622],
    [287,477,784,613,978,749,251,520],
    [536,503,541,382,346,261,648,993],
    [760,80,898,824,551,751,273,189],
    [542,394,469,225,141,56,491,980]]

private def XV : Mat 8 := fromRows _
  [[124,405,677,196,279,995,583,162],
    [332,916,241,181,109,925,64,731],
    [642,477,517,317,99,158,939,216],
    [574,797,895,890,149,982,502,266],
    [259,775,929,61,415,356,448,297],
    [213,134,439,517,706,900,634,84],
    [46,589,835,719,891,850,837,269],
    [686,454,817,80,521,715,197,909]]

private def X1 : Mat 8 := fromRows _
  [[68,689,865,437,689,959,437,689],
    [261,379,689,9,378,883,9,378],
    [144,261,68,126,261,766,126,261],
    [572,185,126,942,185,455,941,185],
    [261,378,689,9,379,883,9,378],
    [243,126,50,496,126,631,496,126],
    [572,185,126,941,185,455,942,185],
    [261,378,689,9,378,883,9,379]]

private theorem Xm1R0 : rowcheck (reflect 469 1) (reflect 469 0) X1 0 = true := by decide +kernel
private theorem Xm1R1 : rowcheck (reflect 469 1) (reflect 469 0) X1 1 = true := by decide +kernel
private theorem Xm1R2 : rowcheck (reflect 469 1) (reflect 469 0) X1 2 = true := by decide +kernel
private theorem Xm1R3 : rowcheck (reflect 469 1) (reflect 469 0) X1 3 = true := by decide +kernel
private theorem Xm1R4 : rowcheck (reflect 469 1) (reflect 469 0) X1 4 = true := by decide +kernel
private theorem Xm1R5 : rowcheck (reflect 469 1) (reflect 469 0) X1 5 = true := by decide +kernel
private theorem Xm1R6 : rowcheck (reflect 469 1) (reflect 469 0) X1 6 = true := by decide +kernel
private theorem Xm1R7 : rowcheck (reflect 469 1) (reflect 469 0) X1 7 = true := by decide +kernel
private theorem Xm1 : (reflect 469 1) * (reflect 469 0) = X1 := by
  apply mul_check (reflect 469 1) (reflect 469 0) X1
  intro i
  fin_cases i
  · exact Xm1R0
  · exact Xm1R1
  · exact Xm1R2
  · exact Xm1R3
  · exact Xm1R4
  · exact Xm1R5
  · exact Xm1R6
  · exact Xm1R7

private def X2 : Mat 8 := fromRows _
  [[97,853,651,795,466,736,795,466],
    [786,147,155,610,29,534,610,29],
    [669,29,543,727,921,417,727,921],
    [601,349,921,291,971,232,290,971],
    [232,214,903,660,602,97,660,601],
    [768,903,525,88,786,282,88,786],
    [601,349,921,290,971,232,291,971],
    [232,214,903,660,601,97,660,602]]

private theorem Xm2R0 : rowcheck (reflect 469 2) X1 X2 0 = true := by decide +kernel
private theorem Xm2R1 : rowcheck (reflect 469 2) X1 X2 1 = true := by decide +kernel
private theorem Xm2R2 : rowcheck (reflect 469 2) X1 X2 2 = true := by decide +kernel
private theorem Xm2R3 : rowcheck (reflect 469 2) X1 X2 3 = true := by decide +kernel
private theorem Xm2R4 : rowcheck (reflect 469 2) X1 X2 4 = true := by decide +kernel
private theorem Xm2R5 : rowcheck (reflect 469 2) X1 X2 5 = true := by decide +kernel
private theorem Xm2R6 : rowcheck (reflect 469 2) X1 X2 6 = true := by decide +kernel
private theorem Xm2R7 : rowcheck (reflect 469 2) X1 X2 7 = true := by decide +kernel
private theorem Xm2 : (reflect 469 2) * X1 = X2 := by
  apply mul_check (reflect 469 2) X1 X2
  intro i
  fin_cases i
  · exact Xm2R0
  · exact Xm2R1
  · exact Xm2R2
  · exact Xm2R3
  · exact Xm2R4
  · exact Xm2R5
  · exact Xm2R6
  · exact Xm2R7

private theorem Xm3R0 : rowcheck (reflect 469 3) X2 XV 0 = true := by decide +kernel
private theorem Xm3R1 : rowcheck (reflect 469 3) X2 XV 1 = true := by decide +kernel
private theorem Xm3R2 : rowcheck (reflect 469 3) X2 XV 2 = true := by decide +kernel
private theorem Xm3R3 : rowcheck (reflect 469 3) X2 XV 3 = true := by decide +kernel
private theorem Xm3R4 : rowcheck (reflect 469 3) X2 XV 4 = true := by decide +kernel
private theorem Xm3R5 : rowcheck (reflect 469 3) X2 XV 5 = true := by decide +kernel
private theorem Xm3R6 : rowcheck (reflect 469 3) X2 XV 6 = true := by decide +kernel
private theorem Xm3R7 : rowcheck (reflect 469 3) X2 XV 7 = true := by decide +kernel
private theorem Xm3 : (reflect 469 3) * X2 = XV := by
  apply mul_check (reflect 469 3) X2 XV
  intro i
  fin_cases i
  · exact Xm3R0
  · exact Xm3R1
  · exact Xm3R2
  · exact Xm3R3
  · exact Xm3R4
  · exact Xm3R5
  · exact Xm3R6
  · exact Xm3R7

theorem X_reflections : X = (192 : K) • anchor 469 := by
  rw [anchor,Xm1,Xm2,Xm3]
  have h : ∀ i j : Fin 8, X i j = (192 : K) * XV i j := by decide +kernel
  exact Matrix.ext fun i j => h i j

private def XL : Mat 8 := fromRows _
  [[1,0,0,0,0,0,0,0],
    [556,1,0,0,0,0,0,0],
    [54,767,1,0,0,0,0,0],
    [86,769,363,1,0,0,0,0],
    [531,449,735,469,1,0,0,0],
    [612,203,556,538,966,1,0,0],
    [928,580,548,71,496,471,1,0],
    [152,298,744,764,995,541,223,1]]

private def XU : Mat 8 := fromRows _
  [[601,67,832,299,91,339,946,834],
    [0,387,397,687,602,215,902,537],
    [0,0,69,91,356,493,392,265],
    [0,0,0,547,719,752,420,934],
    [0,0,0,0,669,0,247,477],
    [0,0,0,0,0,762,964,386],
    [0,0,0,0,0,0,860,145],
    [0,0,0,0,0,0,0,738]]

private theorem detXR0 : lu_row X XL XU 0 = true := by decide +kernel
private theorem detXR1 : lu_row X XL XU 1 = true := by decide +kernel
private theorem detXR2 : lu_row X XL XU 2 = true := by decide +kernel
private theorem detXR3 : lu_row X XL XU 3 = true := by decide +kernel
private theorem detXR4 : lu_row X XL XU 4 = true := by decide +kernel
private theorem detXR5 : lu_row X XL XU 5 = true := by decide +kernel
private theorem detXR6 : lu_row X XL XU 6 = true := by decide +kernel
private theorem detXR7 : lu_row X XL XU 7 = true := by decide +kernel
theorem dx : X.det = 1 := by
  apply check_lu X XL XU 1
  · intro i
    fin_cases i
    · exact detXR0
    · exact detXR1
    · exact detXR2
    · exact detXR3
    · exact detXR4
    · exact detXR5
    · exact detXR6
    · exact detXR7

  · decide +kernel

def Y : Mat 8 := fromRows _
  [[382,192,746,917,349,386,555,615],
    [263,392,116,227,701,501,493,54],
    [41,727,601,582,189,684,944,932],
    [446,8,130,805,575,346,920,309],
    [334,868,432,965,548,53,603,567],
    [395,894,494,601,870,308,335,508],
    [275,127,241,910,199,931,891,846],
    [855,175,23,577,532,979,311,417]]

private def YV : Mat 8 := fromRows _
  [[696,540,963,498,414,455,615,27],
    [46,598,74,197,395,337,819,278],
    [809,342,366,754,973,158,637,351],
    [876,527,744,183,419,847,65,806],
    [561,171,206,633,280,86,750,901],
    [165,118,2,366,555,614,753,672],
    [332,168,867,163,875,159,551,992],
    [702,303,380,803,235,294,181,353]]

private def Y1 : Mat 8 := fromRows _
  [[942,824,396,572,824,554,572,824],
    [1000,379,824,748,378,883,748,378],
    [613,1000,942,126,1000,496,126,1000],
    [437,320,126,68,320,50,67,320],
    [1000,378,824,748,379,883,748,378],
    [513,126,455,766,126,631,766,126],
    [437,320,126,67,320,50,68,320],
    [1000,378,824,748,378,883,748,379]]

private theorem Ym1R0 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 0 = true := by decide +kernel
private theorem Ym1R1 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 1 = true := by decide +kernel
private theorem Ym1R2 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 2 = true := by decide +kernel
private theorem Ym1R3 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 3 = true := by decide +kernel
private theorem Ym1R4 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 4 = true := by decide +kernel
private theorem Ym1R5 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 5 = true := by decide +kernel
private theorem Ym1R6 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 6 = true := by decide +kernel
private theorem Ym1R7 : rowcheck (reflect (-469) 1) (reflect (-469) 0) Y1 7 = true := by decide +kernel
private theorem Ym1 : (reflect (-469) 1) * (reflect (-469) 0) = Y1 := by
  apply mul_check (reflect (-469) 1) (reflect (-469) 0) Y1
  intro i
  fin_cases i
  · exact Ym1R0
  · exact Ym1R1
  · exact Ym1R2
  · exact Ym1R3
  · exact Ym1R4
  · exact Ym1R5
  · exact Ym1R6
  · exact Ym1R7

private def Y2 : Mat 8 := fromRows _
  [[534,281,484,88,164,903,88,164],
    [349,989,727,777,601,97,777,601],
    [971,601,845,155,214,719,155,214],
    [29,786,214,593,669,399,592,669],
    [399,921,736,223,30,534,223,29],
    [871,736,358,795,349,854,795,349],
    [29,786,214,592,669,399,593,669],
    [399,921,736,223,29,534,223,30]]

private theorem Ym2R0 : rowcheck (reflect (-469) 2) Y1 Y2 0 = true := by decide +kernel
private theorem Ym2R1 : rowcheck (reflect (-469) 2) Y1 Y2 1 = true := by decide +kernel
private theorem Ym2R2 : rowcheck (reflect (-469) 2) Y1 Y2 2 = true := by decide +kernel
private theorem Ym2R3 : rowcheck (reflect (-469) 2) Y1 Y2 3 = true := by decide +kernel
private theorem Ym2R4 : rowcheck (reflect (-469) 2) Y1 Y2 4 = true := by decide +kernel
private theorem Ym2R5 : rowcheck (reflect (-469) 2) Y1 Y2 5 = true := by decide +kernel
private theorem Ym2R6 : rowcheck (reflect (-469) 2) Y1 Y2 6 = true := by decide +kernel
private theorem Ym2R7 : rowcheck (reflect (-469) 2) Y1 Y2 7 = true := by decide +kernel
private theorem Ym2 : (reflect (-469) 2) * Y1 = Y2 := by
  apply mul_check (reflect (-469) 2) Y1 Y2
  intro i
  fin_cases i
  · exact Ym2R0
  · exact Ym2R1
  · exact Ym2R2
  · exact Ym2R3
  · exact Ym2R4
  · exact Ym2R5
  · exact Ym2R6
  · exact Ym2R7

private theorem Ym3R0 : rowcheck (reflect (-469) 3) Y2 YV 0 = true := by decide +kernel
private theorem Ym3R1 : rowcheck (reflect (-469) 3) Y2 YV 1 = true := by decide +kernel
private theorem Ym3R2 : rowcheck (reflect (-469) 3) Y2 YV 2 = true := by decide +kernel
private theorem Ym3R3 : rowcheck (reflect (-469) 3) Y2 YV 3 = true := by decide +kernel
private theorem Ym3R4 : rowcheck (reflect (-469) 3) Y2 YV 4 = true := by decide +kernel
private theorem Ym3R5 : rowcheck (reflect (-469) 3) Y2 YV 5 = true := by decide +kernel
private theorem Ym3R6 : rowcheck (reflect (-469) 3) Y2 YV 6 = true := by decide +kernel
private theorem Ym3R7 : rowcheck (reflect (-469) 3) Y2 YV 7 = true := by decide +kernel
private theorem Ym3 : (reflect (-469) 3) * Y2 = YV := by
  apply mul_check (reflect (-469) 3) Y2 YV
  intro i
  fin_cases i
  · exact Ym3R0
  · exact Ym3R1
  · exact Ym3R2
  · exact Ym3R3
  · exact Ym3R4
  · exact Ym3R5
  · exact Ym3R6
  · exact Ym3R7

theorem Y_reflections : Y = (247 : K) • anchor (-469) := by
  rw [anchor,Ym1,Ym2,Ym3]
  have h : ∀ i j : Fin 8, Y i j = (247 : K) * YV i j := by decide +kernel
  exact Matrix.ext fun i j => h i j

private def YL : Mat 8 := fromRows _
  [[1,0,0,0,0,0,0,0],
    [838,1,0,0,0,0,0,0],
    [568,627,1,0,0,0,0,0],
    [297,629,879,1,0,0,0,0],
    [788,637,430,540,1,0,0,0],
    [944,577,838,467,244,1,0,0],
    [389,275,149,938,712,542,1,0],
    [549,87,111,42,418,470,598,1]]

private def YU : Mat 8 := fromRows _
  [[382,192,746,917,349,386,555,615],
    [0,936,548,639,849,922,552,283],
    [0,0,117,290,150,452,495,869],
    [0,0,0,904,918,196,214,831],
    [0,0,0,0,779,0,192,532],
    [0,0,0,0,0,817,843,298],
    [0,0,0,0,0,0,115,277],
    [0,0,0,0,0,0,0,835]]

private theorem detYR0 : lu_row Y YL YU 0 = true := by decide +kernel
private theorem detYR1 : lu_row Y YL YU 1 = true := by decide +kernel
private theorem detYR2 : lu_row Y YL YU 2 = true := by decide +kernel
private theorem detYR3 : lu_row Y YL YU 3 = true := by decide +kernel
private theorem detYR4 : lu_row Y YL YU 4 = true := by decide +kernel
private theorem detYR5 : lu_row Y YL YU 5 = true := by decide +kernel
private theorem detYR6 : lu_row Y YL YU 6 = true := by decide +kernel
private theorem detYR7 : lu_row Y YL YU 7 = true := by decide +kernel
theorem dy : Y.det = 1 := by
  apply check_lu Y YL YU 1
  · intro i
    fin_cases i
    · exact detYR0
    · exact detYR1
    · exact detYR2
    · exact detYR3
    · exact detYR4
    · exact detYR5
    · exact detYR6
    · exact detYR7

  · decide +kernel

private theorem xyR0 : rowcheck Yᵀ X 1 0 = true := by decide +kernel
private theorem xyR1 : rowcheck Yᵀ X 1 1 = true := by decide +kernel
private theorem xyR2 : rowcheck Yᵀ X 1 2 = true := by decide +kernel
private theorem xyR3 : rowcheck Yᵀ X 1 3 = true := by decide +kernel
private theorem xyR4 : rowcheck Yᵀ X 1 4 = true := by decide +kernel
private theorem xyR5 : rowcheck Yᵀ X 1 5 = true := by decide +kernel
private theorem xyR6 : rowcheck Yᵀ X 1 6 = true := by decide +kernel
private theorem xyR7 : rowcheck Yᵀ X 1 7 = true := by decide +kernel
theorem xy : Yᵀ * X = 1 := by
  apply mul_check Yᵀ X 1
  intro i
  fin_cases i
  · exact xyR0
  · exact xyR1
  · exact xyR2
  · exact xyR3
  · exact xyR4
  · exact xyR5
  · exact xyR6
  · exact xyR7

private def Xp : Mat 7 := fromRows _
  [[945,971,105,381,689,46,962],
    [484,109,84,422,948,281,996],
    [390,660,201,615,593,893,512],
    [316,622,271,172,341,809,52],
    [916,474,689,922,167,94,351],
    [515,803,175,178,437,376,363],
    [213,149,110,106,857,360,504]]

private def Xpp : Mat 6 := fromRows _
  [[762,218,274,924,234,715],
    [665,851,379,582,409,173],
    [31,125,17,834,303,569],
    [434,534,792,255,939,36],
    [124,697,746,720,720,187],
    [501,465,241,688,996,249]]

private def Xppp : Mat 5 := fromRows _
  [[661,890,545,131,781],
    [981,232,852,111,655],
    [410,775,507,269,231],
    [85,597,792,961,531],
    [466,233,35,562,44]]

private def Xpppp : Mat 4 := fromRows _
  [[166,52,650,749],
    [300,834,953,296],
    [437,626,586,606],
    [899,953,168,930]]

private def Xppppp : Mat 3 := fromRows _
  [[656,746,177],
    [212,456,658],
    [951,143,940]]

private def Xpppppp : Mat 2 := fromRows _
  [[332,799],
    [215,435]]

private def Xppppppp : Mat 1 := fromRows _
  [[7]]

private theorem verifyXppppppp : charts Xppppppp = 961 :=
  step Xppppppp 883 841 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppppppm : Mat 1 := fromRows _
  [[672]]

private theorem verifyXppppppm : charts Xppppppm = 449 :=
  step Xppppppm 3 403 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppppp : charts Xpppppp = 898 :=
  step Xpppppp 706 189 verifyXppppppp verifyXppppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppppm : Mat 2 := fromRows _
  [[327,764],
    [283,911]]

private def Xpppppmp : Mat 1 := fromRows _
  [[461]]

private theorem verifyXpppppmp : charts Xpppppmp = 379 :=
  step Xpppppmp 273 68 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppppmm : Mat 1 := fromRows _
  [[483]]

private theorem verifyXpppppmm : charts Xpppppmm = 800 :=
  step Xpppppmm 123 852 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppppm : charts Xpppppm = 994 :=
  step Xpppppm 686 65 verifyXpppppmp verifyXpppppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppppp : charts Xppppp = 568 :=
  step Xppppp 966 533 verifyXpppppp verifyXpppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppppm : Mat 3 := fromRows _
  [[556,505,677],
    [739,485,41],
    [315,265,84]]

private def Xppppmp : Mat 2 := fromRows _
  [[920,784],
    [262,58]]

private def Xppppmpp : Mat 1 := fromRows _
  [[99]]

private theorem verifyXppppmpp : charts Xppppmpp = 290 :=
  step Xppppmpp 111 278 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppppmpm : Mat 1 := fromRows _
  [[412]]

private theorem verifyXppppmpm : charts Xppppmpm = 778 :=
  step Xppppmpm 408 491 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppppmp : charts Xppppmp = 428 :=
  step Xppppmp 837 213 verifyXppppmpp verifyXppppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppppmm : Mat 2 := fromRows _
  [[158,234],
    [142,27]]

private def Xppppmmp : Mat 1 := fromRows _
  [[313]]

private theorem verifyXppppmmp : charts Xppppmmp = 914 :=
  step Xppppmmp 768 152 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppppmmm : Mat 1 := fromRows _
  [[66]]

private theorem verifyXppppmmm : charts Xppppmmm = 690 :=
  step Xppppmmm 753 326 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppppmm : charts Xppppmm = 111 :=
  step Xppppmm 165 527 verifyXppppmmp verifyXppppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppppm : charts Xppppm = 310 :=
  step Xppppm 788 20 verifyXppppmp verifyXppppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppp : charts Xpppp = 228 :=
  step Xpppp 864 159 verifyXppppp verifyXppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppm : Mat 4 := fromRows _
  [[973,19,618,150],
    [375,92,845,923],
    [834,546,539,10],
    [369,277,124,737]]

private def Xpppmp : Mat 3 := fromRows _
  [[728,980,368],
    [451,476,269],
    [362,499,877]]

private def Xpppmpp : Mat 2 := fromRows _
  [[541,314],
    [757,978]]

private def Xpppmppp : Mat 1 := fromRows _
  [[949]]

private theorem verifyXpppmppp : charts Xpppmppp = 437 :=
  step Xpppmppp 171 612 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmppm : Mat 1 := fromRows _
  [[990]]

private theorem verifyXpppmppm : charts Xpppmppm = 649 :=
  step Xpppmppm 56 454 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmpp : charts Xpppmpp = 937 :=
  step Xpppmpp 296 469 verifyXpppmppp verifyXpppmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmpm : Mat 2 := fromRows _
  [[791,99],
    [197,47]]

private def Xpppmpmp : Mat 1 := fromRows _
  [[653]]

private theorem verifyXpppmpmp : charts Xpppmpmp = 399 :=
  step Xpppmpmp 54 537 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmpmm : Mat 1 := fromRows _
  [[606]]

private theorem verifyXpppmpmm : charts Xpppmpmm = 41 :=
  step Xpppmpmm 379 502 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmpm : charts Xpppmpm = 830 :=
  step Xpppmpm 916 129 verifyXpppmpmp verifyXpppmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmp : charts Xpppmp = 745 :=
  step Xpppmp 609 390 verifyXpppmpp verifyXpppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmm : Mat 3 := fromRows _
  [[530,700,398],
    [947,943,255],
    [821,506,624]]

private def Xpppmmp : Mat 2 := fromRows _
  [[696,596],
    [408,649]]

private def Xpppmmpp : Mat 1 := fromRows _
  [[497]]

private theorem verifyXpppmmpp : charts Xpppmmpp = 197 :=
  step Xpppmmpp 776 356 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmmpm : Mat 1 := fromRows _
  [[890]]

private theorem verifyXpppmmpm : charts Xpppmmpm = 975 :=
  step Xpppmmpm 590 412 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmmp : charts Xpppmmp = 749 :=
  step Xpppmmp 857 241 verifyXpppmmpp verifyXpppmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmmm : Mat 2 := fromRows _
  [[264,212],
    [400,754]]

private def Xpppmmmp : Mat 1 := fromRows _
  [[434]]

private theorem verifyXpppmmmp : charts Xpppmmmp = 328 :=
  step Xpppmmmp 617 254 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpppmmmm : Mat 1 := fromRows _
  [[351]]

private theorem verifyXpppmmmm : charts Xpppmmmm = 907 :=
  step Xpppmmmm 43 320 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmmm : charts Xpppmmm = 83 :=
  step Xpppmmm 99 399 verifyXpppmmmp verifyXpppmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppmm : charts Xpppmm = 799 :=
  step Xpppmm 990 103 verifyXpppmmp verifyXpppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpppm : charts Xpppm = 179 :=
  step Xpppm 836 709 verifyXpppmp verifyXpppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppp : charts Xppp = 30 :=
  step Xppp 599 292 verifyXpppp verifyXpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppm : Mat 5 := fromRows _
  [[809,715,765,475,711],
    [909,808,445,80,280],
    [411,767,863,844,26],
    [806,883,173,837,40],
    [51,526,618,61,363]]

private def Xppmp : Mat 4 := fromRows _
  [[398,91,612,592],
    [535,643,958,237],
    [757,645,464,633],
    [836,738,274,890]]

private def Xppmpp : Mat 3 := fromRows _
  [[698,585,872],
    [968,585,51],
    [211,289,34]]

private def Xppmppp : Mat 2 := fromRows _
  [[589,157],
    [736,276]]

private def Xppmpppp : Mat 1 := fromRows _
  [[795]]

private theorem verifyXppmpppp : charts Xppmpppp = 619 :=
  step Xppmpppp 90 535 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmpppm : Mat 1 := fromRows _
  [[457]]

private theorem verifyXppmpppm : charts Xppmpppm = 15 :=
  step Xppmpppm 575 104 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmppp : charts Xppmppp = 746 :=
  step Xppmppp 891 719 verifyXppmpppp verifyXppmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmppm : Mat 2 := fromRows _
  [[382,221],
    [54,365]]

private def Xppmppmp : Mat 1 := fromRows _
  [[239]]

private theorem verifyXppmppmp : charts Xppmppmp = 393 :=
  step Xppmppmp 803 708 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmppmm : Mat 1 := fromRows _
  [[143]]

private theorem verifyXppmppmm : charts Xppmppmm = 741 :=
  step Xppmppmm 1002 874 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmppm : charts Xppmppm = 514 :=
  step Xppmppm 382 625 verifyXppmppmp verifyXppmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmpp : charts Xppmpp = 87 :=
  step Xppmpp 843 857 verifyXppmppp verifyXppmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmpm : Mat 3 := fromRows _
  [[345,484,649],
    [14,212,686],
    [493,101,538]]

private def Xppmpmp : Mat 2 := fromRows _
  [[694,94],
    [642,736]]

private def Xppmpmpp : Mat 1 := fromRows _
  [[594]]

private theorem verifyXppmpmpp : charts Xppmpmpp = 315 :=
  step Xppmpmpp 485 895 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmpmpm : Mat 1 := fromRows _
  [[365]]

private theorem verifyXppmpmpm : charts Xppmpmpm = 973 :=
  step Xppmpmpm 907 851 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmpmp : charts Xppmpmp = 109 :=
  step Xppmpmp 241 182 verifyXppmpmpp verifyXppmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmpmm : Mat 2 := fromRows _
  [[732,466],
    [827,1007]]

private def Xppmpmmp : Mat 1 := fromRows _
  [[378]]

private theorem verifyXppmpmmp : charts Xppmpmmp = 395 :=
  step Xppmpmmp 607 91 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmpmmm : Mat 1 := fromRows _
  [[564]]

private theorem verifyXppmpmmm : charts Xppmpmmm = 749 :=
  step Xppmpmmm 984 138 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmpmm : charts Xppmpmm = 286 :=
  step Xppmpmm 223 911 verifyXppmpmmp verifyXppmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmpm : charts Xppmpm = 603 :=
  step Xppmpm 522 44 verifyXppmpmp verifyXppmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmp : charts Xppmp = 813 :=
  step Xppmp 263 61 verifyXppmpp verifyXppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmm : Mat 4 := fromRows _
  [[382,215,933,363],
    [964,93,234,260],
    [442,816,36,602],
    [602,29,302,694]]

private def Xppmmp : Mat 3 := fromRows _
  [[985,449,574],
    [149,727,926],
    [787,677,350]]

private def Xppmmpp : Mat 2 := fromRows _
  [[521,784],
    [774,74]]

private def Xppmmppp : Mat 1 := fromRows _
  [[512]]

private theorem verifyXppmmppp : charts Xppmmppp = 197 :=
  step Xppmmppp 653 233 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmppm : Mat 1 := fromRows _
  [[894]]

private theorem verifyXppmmppm : charts Xppmmppm = 902 :=
  step Xppmmppm 593 461 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmpp : charts Xppmmpp = 359 :=
  step Xppmmpp 346 293 verifyXppmmppp verifyXppmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmpm : Mat 2 := fromRows _
  [[820,755],
    [403,984]]

private def Xppmmpmp : Mat 1 := fromRows _
  [[622]]

private theorem verifyXppmmpmp : charts Xppmmpmp = 573 :=
  step Xppmmpmp 860 13 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmpmm : Mat 1 := fromRows _
  [[116]]

private theorem verifyXppmmpmm : charts Xppmmpmm = 671 :=
  step Xppmmpmm 69 272 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmpm : charts Xppmmpm = 348 :=
  step Xppmmpm 585 154 verifyXppmmpmp verifyXppmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmp : charts Xppmmp = 564 :=
  step Xppmmp 658 565 verifyXppmmpp verifyXppmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmm : Mat 3 := fromRows _
  [[31,805,573],
    [842,773,308],
    [836,242,184]]

private def Xppmmmp : Mat 2 := fromRows _
  [[339,429],
    [22,980]]

private def Xppmmmpp : Mat 1 := fromRows _
  [[424]]

private theorem verifyXppmmmpp : charts Xppmmmpp = 836 :=
  step Xppmmmpp 679 749 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmmpm : Mat 1 := fromRows _
  [[564]]

private theorem verifyXppmmmpm : charts Xppmmmpm = 749 :=
  step Xppmmmpm 984 138 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmmp : charts Xppmmmp = 297 :=
  step Xppmmmp 92 606 verifyXppmmmpp verifyXppmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmmm : Mat 2 := fromRows _
  [[41,168],
    [680,764]]

private def Xppmmmmp : Mat 1 := fromRows _
  [[62]]

private theorem verifyXppmmmmp : charts Xppmmmmp = 193 :=
  step Xppmmmmp 993 397 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xppmmmmm : Mat 1 := fromRows _
  [[935]]

private theorem verifyXppmmmmm : charts Xppmmmmm = 579 :=
  step Xppmmmmm 387 861 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmmm : charts Xppmmmm = 309 :=
  step Xppmmmm 985 782 verifyXppmmmmp verifyXppmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmmm : charts Xppmmm = 498 :=
  step Xppmmm 473 370 verifyXppmmmp verifyXppmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppmm : charts Xppmm = 103 :=
  step Xppmm 382 625 verifyXppmmp verifyXppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXppm : charts Xppm = 982 :=
  step Xppm 649 758 verifyXppmp verifyXppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpp : charts Xpp = 339 :=
  step Xpp 767 297 verifyXppp verifyXppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpm : Mat 6 := fromRows _
  [[804,633,915,428,608,289],
    [432,831,883,691,160,230],
    [934,471,177,260,272,491],
    [280,694,796,392,913,589],
    [890,386,713,851,430,922],
    [40,66,4,895,14,24]]

private def Xpmp : Mat 5 := fromRows _
  [[747,862,529,854,842],
    [906,538,162,642,637],
    [79,390,287,877,313],
    [269,936,265,748,333],
    [843,955,880,153,417]]

private def Xpmpp : Mat 4 := fromRows _
  [[654,479,881,556],
    [879,710,919,189],
    [251,211,163,907],
    [515,617,499,933]]

private def Xpmppp : Mat 3 := fromRows _
  [[574,909,800],
    [753,648,30],
    [302,461,26]]

private def Xpmpppp : Mat 2 := fromRows _
  [[428,781],
    [689,220]]

private def Xpmppppp : Mat 1 := fromRows _
  [[311]]

private theorem verifyXpmppppp : charts Xpmppppp = 144 :=
  step Xpmppppp 152 166 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmppppm : Mat 1 := fromRows _
  [[543]]

private theorem verifyXpmppppm : charts Xpmppppm = 789 :=
  step Xpmppppm 562 296 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpppp : charts Xpmpppp = 468 :=
  step Xpmpppp 294 345 verifyXpmppppp verifyXpmppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpppm : Mat 2 := fromRows _
  [[753,199],
    [77,71]]

private def Xpmpppmp : Mat 1 := fromRows _
  [[598]]

private theorem verifyXpmpppmp : charts Xpmpppmp = 592 :=
  step Xpmpppmp 662 120 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpppmm : Mat 1 := fromRows _
  [[323]]

private theorem verifyXpmpppmm : charts Xpmpppmm = 608 :=
  step Xpmpppmm 109 962 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpppm : charts Xpmpppm = 683 :=
  step Xpmpppm 550 106 verifyXpmpppmp verifyXpmpppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmppp : charts Xpmppp = 836 :=
  step Xpmppp 458 928 verifyXpmpppp verifyXpmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmppm : Mat 3 := fromRows _
  [[280,739,88],
    [886,821,256],
    [1001,824,751]]

private def Xpmppmp : Mat 2 := fromRows _
  [[631,729],
    [705,872]]

private def Xpmppmpp : Mat 1 := fromRows _
  [[699]]

private theorem verifyXpmppmpp : charts Xpmppmpp = 765 :=
  step Xpmppmpp 160 863 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmppmpm : Mat 1 := fromRows _
  [[849]]

private theorem verifyXpmppmpm : charts Xpmppmpm = 635 :=
  step Xpmppmpm 844 94 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmppmp : charts Xpmppmp = 456 :=
  step Xpmppmp 918 402 verifyXpmppmpp verifyXpmppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmppmm : Mat 2 := fromRows _
  [[51,208],
    [979,551]]

private def Xpmppmmp : Mat 1 := fromRows _
  [[671]]

private theorem verifyXpmppmmp : charts Xpmppmmp = 783 :=
  step Xpmppmmp 503 378 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmppmmm : Mat 1 := fromRows _
  [[474]]

private theorem verifyXpmppmmm : charts Xpmppmmm = 332 :=
  step Xpmppmmm 342 32 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmppmm : charts Xpmppmm = 828 :=
  step Xpmppmm 912 222 verifyXpmppmmp verifyXpmppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmppm : charts Xpmppm = 20 :=
  step Xpmppm 79 745 verifyXpmppmp verifyXpmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpp : charts Xpmpp = 453 :=
  step Xpmpp 533 513 verifyXpmppp verifyXpmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpm : Mat 4 := fromRows _
  [[914,772,860,618],
    [131,162,700,259],
    [3,925,835,941],
    [503,619,857,837]]

private def Xpmpmp : Mat 3 := fromRows _
  [[143,224,283],
    [370,154,102],
    [392,693,752]]

private def Xpmpmpp : Mat 2 := fromRows _
  [[139,538],
    [868,374]]

private def Xpmpmppp : Mat 1 := fromRows _
  [[469]]

private theorem verifyXpmpmppp : charts Xpmpmppp = 2 :=
  step Xpmpmppp 775 774 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmppm : Mat 1 := fromRows _
  [[485]]

private theorem verifyXpmpmppm : charts Xpmpmppm = 882 :=
  step Xpmpmppm 409 123 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmpp : charts Xpmpmpp = 247 :=
  step Xpmpmpp 800 563 verifyXpmpmppp verifyXpmpmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmpm : Mat 2 := fromRows _
  [[153,871],
    [32,525]]

private def Xpmpmpmp : Mat 1 := fromRows _
  [[973]]

private theorem verifyXpmpmpmp : charts Xpmpmpmp = 723 :=
  step Xpmpmpmp 836 709 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmpmm : Mat 1 := fromRows _
  [[23]]

private theorem verifyXpmpmpmm : charts Xpmpmpmm = 481 :=
  step Xpmpmpmm 967 688 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmpm : charts Xpmpmpm = 104 :=
  step Xpmpmpm 819 312 verifyXpmpmpmp verifyXpmpmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmp : charts Xpmpmp = 839 :=
  step Xpmpmp 1002 874 verifyXpmpmpp verifyXpmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmm : Mat 3 := fromRows _
  [[753,318,787],
    [823,988,645],
    [670,276,985]]

private def Xpmpmmp : Mat 2 := fromRows _
  [[210,617],
    [518,283]]

private def Xpmpmmpp : Mat 1 := fromRows _
  [[595]]

private theorem verifyXpmpmmpp : charts Xpmpmmpp = 135 :=
  step Xpmpmmpp 601 885 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmmpm : Mat 1 := fromRows _
  [[9]]

private theorem verifyXpmpmmpm : charts Xpmpmmpm = 929 :=
  step Xpmpmmpm 101 883 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmmp : charts Xpmpmmp = 240 :=
  step Xpmpmmp 373 869 verifyXpmpmmpp verifyXpmpmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmmm : Mat 2 := fromRows _
  [[750,735],
    [363,791]]

private def Xpmpmmmp : Mat 1 := fromRows _
  [[734]]

private theorem verifyXpmpmmmp : charts Xpmpmmmp = 51 :=
  step Xpmpmmmp 777 223 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmpmmmm : Mat 1 := fromRows _
  [[944]]

private theorem verifyXpmpmmmm : charts Xpmpmmmm = 821 :=
  step Xpmpmmmm 268 107 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmmm : charts Xpmpmmm = 784 :=
  step Xpmpmmm 614 423 verifyXpmpmmmp verifyXpmpmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpmm : charts Xpmpmm = 346 :=
  step Xpmpmm 550 106 verifyXpmpmmp verifyXpmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmpm : charts Xpmpm = 118 :=
  step Xpmpm 161 515 verifyXpmpmp verifyXpmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmp : charts Xpmp = 680 :=
  step Xpmp 317 610 verifyXpmpp verifyXpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmm : Mat 5 := fromRows _
  [[787,872,462,1004,983],
    [843,270,545,658,87],
    [516,247,337,750,12],
    [613,13,496,20,133],
    [473,358,743,279,374]]

private def Xpmmp : Mat 4 := fromRows _
  [[971,965,470,522],
    [475,393,994,70],
    [190,805,1006,417],
    [567,458,839,259]]

private def Xpmmpp : Mat 3 := fromRows _
  [[319,592,581],
    [170,38,16],
    [820,733,459]]

private def Xpmmppp : Mat 2 := fromRows _
  [[228,874],
    [225,799]]

private def Xpmmpppp : Mat 1 := fromRows _
  [[469]]

private theorem verifyXpmmpppp : charts Xpmmpppp = 2 :=
  step Xpmmpppp 775 774 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmpppm : Mat 1 := fromRows _
  [[635]]

private theorem verifyXpmmpppm : charts Xpmmpppm = 376 :=
  step Xpmmpppm 798 374 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmppp : charts Xpmmppp = 401 :=
  step Xpmmppp 141 969 verifyXpmmpppp verifyXpmmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmppm : Mat 2 := fromRows _
  [[299,175],
    [152,395]]

private def Xpmmppmp : Mat 1 := fromRows _
  [[979]]

private theorem verifyXpmmppmp : charts Xpmmppmp = 110 :=
  step Xpmmppmp 835 358 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmppmm : Mat 1 := fromRows _
  [[387]]

private theorem verifyXpmmppmm : charts Xpmmppmm = 573 :=
  step Xpmmppmm 996 149 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmppm : charts Xpmmppm = 83 :=
  step Xpmmppm 37 193 verifyXpmmppmp verifyXpmmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmpp : charts Xpmmpp = 883 :=
  step Xpmmpp 350 587 verifyXpmmppp verifyXpmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmpm : Mat 3 := fromRows _
  [[685,535,917],
    [720,217,554],
    [284,221,397]]

private def Xpmmpmp : Mat 2 := fromRows _
  [[588,477],
    [429,944]]

private def Xpmmpmpp : Mat 1 := fromRows _
  [[1006]]

private theorem verifyXpmmpmpp : charts Xpmmpmpp = 1001 :=
  step Xpmmpmpp 504 252 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmpmpm : Mat 1 := fromRows _
  [[78]]

private theorem verifyXpmmpmpm : charts Xpmmpmpm = 980 :=
  step Xpmmpmpm 281 629 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmpmp : charts Xpmmpmp = 71 :=
  step Xpmmpmp 406 318 verifyXpmmpmpp verifyXpmmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmpmm : Mat 2 := fromRows _
  [[238,226],
    [347,447]]

private def Xpmmpmmp : Mat 1 := fromRows _
  [[997]]

private theorem verifyXpmmpmmp : charts Xpmmpmmp = 866 :=
  step Xpmmpmmp 642 388 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmpmmm : Mat 1 := fromRows _
  [[776]]

private theorem verifyXpmmpmmm : charts Xpmmpmmm = 198 :=
  step Xpmmpmmm 735 470 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmpmm : charts Xpmmpmm = 790 :=
  step Xpmmpmm 38 430 verifyXpmmpmmp verifyXpmmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmpm : charts Xpmmpm = 424 :=
  step Xpmmpm 328 742 verifyXpmmpmp verifyXpmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmp : charts Xpmmp = 837 :=
  step Xpmmp 709 802 verifyXpmmpp verifyXpmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmm : Mat 4 := fromRows _
  [[467,735,621,500],
    [206,26,476,807],
    [21,852,418,790],
    [909,542,196,346]]

private def Xpmmmp : Mat 3 := fromRows _
  [[0,940,906],
    [722,720,276],
    [104,872,151]]

private def Xpmmmpp : Mat 2 := fromRows _
  [[88,985],
    [985,773]]

private def Xpmmmppp : Mat 1 := fromRows _
  [[177]]

private theorem verifyXpmmmppp : charts Xpmmmppp = 960 :=
  step Xpmmmppp 992 86 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmppm : Mat 1 := fromRows _
  [[662]]

private theorem verifyXpmmmppm : charts Xpmmmppm = 672 :=
  step Xpmmmppm 487 490 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmpp : charts Xpmmmpp = 673 :=
  step Xpmmmpp 975 58 verifyXpmmmppp verifyXpmmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmpm : Mat 2 := fromRows _
  [[343,576],
    [759,538]]

private def Xpmmmpmp : Mat 1 := fromRows _
  [[18]]

private theorem verifyXpmmmpmp : charts Xpmmmpmp = 686 :=
  step Xpmmmpmp 478 831 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmpmm : Mat 1 := fromRows _
  [[428]]

private theorem verifyXpmmmpmm : charts Xpmmmpmm = 455 :=
  step Xpmmmpmm 294 345 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmpm : charts Xpmmmpm = 119 :=
  step Xpmmmpm 44 475 verifyXpmmmpmp verifyXpmmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmp : charts Xpmmmp = 376 :=
  step Xpmmmp 1 1008 verifyXpmmmpp verifyXpmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmm : Mat 3 := fromRows _
  [[840,929,36],
    [886,665,971],
    [284,221,397]]

private def Xpmmmmp : Mat 2 := fromRows _
  [[147,296],
    [326,602]]

private def Xpmmmmpp : Mat 1 := fromRows _
  [[959]]

private theorem verifyXpmmmmpp : charts Xpmmmmpp = 528 :=
  step Xpmmmmpp 453 732 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmmpm : Mat 1 := fromRows _
  [[24]]

private theorem verifyXpmmmmpm : charts Xpmmmmpm = 434 :=
  step Xpmmmmpm 444 351 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmmp : charts Xpmmmmp = 464 :=
  step Xpmmmmp 75 311 verifyXpmmmmpp verifyXpmmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmmm : Mat 2 := fromRows _
  [[70,482],
    [28,837]]

private def Xpmmmmmp : Mat 1 := fromRows _
  [[249]]

private theorem verifyXpmmmmmp : charts Xpmmmmmp = 558 :=
  step Xpmmmmmp 448 712 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xpmmmmmm : Mat 1 := fromRows _
  [[890]]

private theorem verifyXpmmmmmm : charts Xpmmmmmm = 975 :=
  step Xpmmmmmm 590 412 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmmm : charts Xpmmmmm = 48 :=
  step Xpmmmmm 739 117 verifyXpmmmmmp verifyXpmmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmmm : charts Xpmmmm = 769 :=
  step Xpmmmm 6 825 verifyXpmmmmp verifyXpmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmmm : charts Xpmmm = 774 :=
  step Xpmmm 774 760 verifyXpmmmp verifyXpmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpmm : charts Xpmm = 381 :=
  step Xpmm 557 276 verifyXpmmp verifyXpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXpm : charts Xpm = 155 :=
  step Xpm 183 240 verifyXpmp verifyXpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXp : charts Xp = 47 :=
  step Xp 16 683 verifyXpp verifyXpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xm : Mat 7 := fromRows _
  [[372,783,605,928,365,133,531],
    [853,98,285,878,285,431,740],
    [305,493,409,108,434,235,478],
    [413,682,734,620,380,266,898],
    [53,13,949,36,725,785,813],
    [466,315,378,503,927,151,747],
    [579,417,900,829,224,558,45]]

private def Xmp : Mat 6 := fromRows _
  [[439,841,460,462,208,229],
    [997,926,369,379,367,785],
    [329,478,239,901,630,705],
    [835,579,786,335,712,605],
    [784,761,872,49,442,346],
    [335,932,246,285,8,952]]

private def Xmpp : Mat 5 := fromRows _
  [[793,565,997,868,672],
    [677,583,606,768,692],
    [164,601,215,409,480],
    [33,511,33,1007,1002],
    [693,492,690,400,491]]

private def Xmppp : Mat 4 := fromRows _
  [[743,174,737,668],
    [680,708,400,115],
    [410,3,150,664],
    [389,60,565,456]]

private def Xmpppp : Mat 3 := fromRows _
  [[907,692,763],
    [672,148,936],
    [205,2,340]]

private def Xmppppp : Mat 2 := fromRows _
  [[916,558],
    [957,540]]

private def Xmpppppp : Mat 1 := fromRows _
  [[93]]

private theorem verifyXmpppppp : charts Xmpppppp = 433 :=
  step Xmpppppp 848 340 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpppppm : Mat 1 := fromRows _
  [[446]]

private theorem verifyXmpppppm : charts Xmpppppm = 867 :=
  step Xmpppppm 465 195 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppppp : charts Xmppppp = 453 :=
  step Xmppppp 669 161 verifyXmpppppp verifyXmpppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppppm : Mat 2 := fromRows _
  [[617,918],
    [576,830]]

private def Xmppppmp : Mat 1 := fromRows _
  [[954]]

private theorem verifyXmppppmp : charts Xmppppmp = 3 :=
  step Xmppppmp 355 18 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppppmm : Mat 1 := fromRows _
  [[273]]

private theorem verifyXmppppmm : charts Xmppppmm = 138 :=
  step Xmppppmm 232 115 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppppm : charts Xmppppm = 996 :=
  step Xmppppm 929 457 verifyXmppppmp verifyXmppppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpppp : charts Xmpppp = 77 :=
  step Xmpppp 999 480 verifyXmppppp verifyXmppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpppm : Mat 3 := fromRows _
  [[709,584,316],
    [701,439,711],
    [801,694,65]]

private def Xmpppmp : Mat 2 := fromRows _
  [[212,291],
    [200,240]]

private def Xmpppmpp : Mat 1 := fromRows _
  [[521]]

private theorem verifyXmpppmpp : charts Xmpppmpp = 990 :=
  step Xmpppmpp 346 293 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpppmpm : Mat 1 := fromRows _
  [[275]]

private theorem verifyXmpppmpm : charts Xmpppmpm = 51 :=
  step Xmpppmpm 786 232 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpppmp : charts Xmpppmp = 611 :=
  step Xmpppmp 919 373 verifyXmpppmpp verifyXmpppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpppmm : Mat 2 := fromRows _
  [[123,153],
    [153,802]]

private def Xmpppmmp : Mat 1 := fromRows _
  [[719]]

private theorem verifyXmpppmmp : charts Xmpppmmp = 657 :=
  step Xmpppmmp 604 690 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpppmmm : Mat 1 := fromRows _
  [[56]]

private theorem verifyXmpppmmm : charts Xmpppmmm = 901 :=
  step Xmpppmmm 832 477 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpppmm : charts Xmpppmm = 170 :=
  step Xmpppmm 415 703 verifyXmpppmmp verifyXmpppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpppm : charts Xmpppm = 276 :=
  step Xmpppm 982 238 verifyXmpppmp verifyXmpppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppp : charts Xmppp = 142 :=
  step Xmppp 910 684 verifyXmpppp verifyXmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppm : Mat 4 := fromRows _
  [[244,815,449,87],
    [112,829,56,402],
    [25,538,130,974],
    [376,196,145,912]]

private def Xmppmp : Mat 3 := fromRows _
  [[24,312,737],
    [43,43,265],
    [16,572,379]]

private def Xmppmpp : Mat 2 := fromRows _
  [[475,975],
    [897,432]]

private def Xmppmppp : Mat 1 := fromRows _
  [[424]]

private theorem verifyXmppmppp : charts Xmppmppp = 836 :=
  step Xmppmppp 679 749 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmppm : Mat 1 := fromRows _
  [[11]]

private theorem verifyXmppmppm : charts Xmppmppm = 889 :=
  step Xmppmppm 925 101 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmpp : charts Xmppmpp = 150 :=
  step Xmppmpp 354 215 verifyXmppmppp verifyXmppmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmpm : Mat 2 := fromRows _
  [[30,949],
    [4,305]]

private def Xmppmpmp : Mat 1 := fromRows _
  [[150]]

private theorem verifyXmppmpmp : charts Xmppmpmp = 708 :=
  step Xmppmpmp 862 386 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmpmm : Mat 1 := fromRows _
  [[696]]

private theorem verifyXmppmpmm : charts Xmppmpmm = 914 :=
  step Xmppmpmm 857 241 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmpm : charts Xmppmpm = 283 :=
  step Xmppmpm 651 174 verifyXmppmpmp verifyXmppmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmp : charts Xmppmp = 218 :=
  step Xmppmp 444 351 verifyXmppmpp verifyXmppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmm : Mat 3 := fromRows _
  [[798,393,910],
    [450,989,691],
    [164,916,167]]

private def Xmppmmp : Mat 2 := fromRows _
  [[678,623],
    [704,205]]

private def Xmppmmpp : Mat 1 := fromRows _
  [[256]]

private theorem verifyXmppmmpp : charts Xmppmmpp = 50 :=
  step Xmppmmpp 903 459 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmmpm : Mat 1 := fromRows _
  [[590]]

private theorem verifyXmppmmpm : charts Xmppmmpm = 6 :=
  step Xmppmmpm 70 406 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmmp : charts Xmppmmp = 18 :=
  step Xmppmmp 425 854 verifyXmppmmpp verifyXmppmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmmm : Mat 2 := fromRows _
  [[462,300],
    [706,890]]

private def Xmppmmmp : Mat 1 := fromRows _
  [[280]]

private theorem verifyXmppmmmp : charts Xmppmmmp = 303 :=
  step Xmppmmmp 79 745 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmppmmmm : Mat 1 := fromRows _
  [[540]]

private theorem verifyXmppmmmm : charts Xmppmmmm = 2 :=
  step Xmppmmmm 235 234 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmmm : charts Xmppmmm = 583 :=
  step Xmppmmm 778 893 verifyXmppmmmp verifyXmppmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppmm : charts Xmppmm = 429 :=
  step Xmppmm 812 633 verifyXmppmmp verifyXmppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmppm : charts Xmppm = 300 :=
  step Xmppm 313 818 verifyXmppmp verifyXmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpp : charts Xmpp = 270 :=
  step Xmpp 535 916 verifyXmppp verifyXmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpm : Mat 5 := fromRows _
  [[797,506,986,815,114],
    [231,603,319,119,351],
    [222,250,560,145,461],
    [108,666,79,770,125],
    [245,37,913,282,429]]

private def Xmpmp : Mat 4 := fromRows _
  [[191,246,600,318],
    [352,5,70,141],
    [552,818,379,542],
    [395,805,731,394]]

private def Xmpmpp : Mat 3 := fromRows _
  [[563,988,567],
    [363,672,889],
    [898,884,465]]

private def Xmpmppp : Mat 2 := fromRows _
  [[444,991],
    [370,217]]

private def Xmpmpppp : Mat 1 := fromRows _
  [[334]]

private theorem verifyXmpmpppp : charts Xmpmpppp = 444 :=
  step Xmpmpppp 756 706 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmpppm : Mat 1 := fromRows _
  [[847]]

private theorem verifyXmpmpppm : charts Xmpmpppm = 1000 :=
  step Xmpmpppm 94 879 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmppp : charts Xmpmppp = 484 :=
  step Xmpmppp 195 41 verifyXmpmpppp verifyXmpmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmppm : Mat 2 := fromRows _
  [[594,977],
    [124,805]]

private def Xmpmppmp : Mat 1 := fromRows _
  [[113]]

private theorem verifyXmpmppmp : charts Xmpmppmp = 349 :=
  step Xmpmppmp 416 1000 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmppmm : Mat 1 := fromRows _
  [[485]]

private theorem verifyXmpmppmm : charts Xmpmppmm = 882 :=
  step Xmpmppmm 409 123 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmppm : charts Xmpmppm = 823 :=
  step Xmpmppm 485 895 verifyXmpmppmp verifyXmpmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmpp : charts Xmpmpp = 425 :=
  step Xmpmpp 814 544 verifyXmpmppp verifyXmpmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmpm : Mat 3 := fromRows _
  [[229,764,529],
    [252,229,967],
    [506,174,795]]

private def Xmpmpmp : Mat 2 := fromRows _
  [[980,791],
    [713,842]]

private def Xmpmpmpp : Mat 1 := fromRows _
  [[552]]

private theorem verifyXmpmpmpp : charts Xmpmpmpp = 15 :=
  step Xmpmpmpp 905 434 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmpmpm : Mat 1 := fromRows _
  [[235]]

private theorem verifyXmpmpmpm : charts Xmpmpmpm = 271 :=
  step Xmpmpmpm 714 539 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmpmp : charts Xmpmpmp = 889 :=
  step Xmpmpmp 36 639 verifyXmpmpmpp verifyXmpmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmpmm : Mat 2 := fromRows _
  [[606,223],
    [939,214]]

private def Xmpmpmmp : Mat 1 := fromRows _
  [[637]]

private theorem verifyXmpmpmmp : charts Xmpmpmmp = 859 :=
  step Xmpmpmmp 650 798 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmpmmm : Mat 1 := fromRows _
  [[540]]

private theorem verifyXmpmpmmm : charts Xmpmpmmm = 2 :=
  step Xmpmpmmm 235 234 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmpmm : charts Xmpmpmm = 200 :=
  step Xmpmpmm 379 502 verifyXmpmpmmp verifyXmpmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmpm : charts Xmpmpm = 467 :=
  step Xmpmpm 136 208 verifyXmpmpmp verifyXmpmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmp : charts Xmpmp = 918 :=
  step Xmpmp 247 855 verifyXmpmpp verifyXmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmm : Mat 4 := fromRows _
  [[697,223,406,432],
    [550,1005,696,54],
    [212,650,629,936],
    [259,536,831,148]]

private def Xmpmmp : Mat 3 := fromRows _
  [[173,697,234],
    [377,46,932],
    [845,371,86]]

private def Xmpmmpp : Mat 2 := fromRows _
  [[722,425],
    [738,63]]

private def Xmpmmppp : Mat 1 := fromRows _
  [[948]]

private theorem verifyXmpmmppp : charts Xmpmmppp = 316 :=
  step Xmpmmppp 824 179 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmppm : Mat 1 := fromRows _
  [[80]]

private theorem verifyXmpmmppm : charts Xmpmmppm = 664 :=
  step Xmpmmppm 436 281 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmpp : charts Xmpmmpp = 417 :=
  step Xmpmmpp 568 508 verifyXmpmmppp verifyXmpmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmpm : Mat 2 := fromRows _
  [[636,994],
    [754,51]]

private def Xmpmmpmp : Mat 1 := fromRows _
  [[460]]

private theorem verifyXmpmmpmp : charts Xmpmmpmp = 291 :=
  step Xmpmmpmp 893 255 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmpmm : Mat 1 := fromRows _
  [[474]]

private theorem verifyXmpmmpmm : charts Xmpmmpmm = 332 :=
  step Xmpmmpmm 342 32 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmpm : charts Xmpmmpm = 222 :=
  step Xmpmmpm 198 375 verifyXmpmmpmp verifyXmpmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmp : charts Xmpmmp = 908 :=
  step Xmpmmp 29 88 verifyXmpmmpp verifyXmpmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmm : Mat 3 := fromRows _
  [[217,207,826],
    [959,169,874],
    [785,764,196]]

private def Xmpmmmp : Mat 2 := fromRows _
  [[920,795],
    [375,730]]

private def Xmpmmmpp : Mat 1 := fromRows _
  [[850]]

private theorem verifyXmpmmmpp : charts Xmpmmmpp = 954 :=
  step Xmpmmmpp 364 309 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmmpm : Mat 1 := fromRows _
  [[511]]

private theorem verifyXmpmmmpm : charts Xmpmmmpm = 211 :=
  step Xmpmmmpm 471 734 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmmp : charts Xmpmmmp = 659 :=
  step Xmpmmmp 837 213 verifyXmpmmmpp verifyXmpmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmmm : Mat 2 := fromRows _
  [[301,187],
    [306,791]]

private def Xmpmmmmp : Mat 1 := fromRows _
  [[87]]

private theorem verifyXmpmmmmp : charts Xmpmmmmp = 504 :=
  step Xmpmmmmp 172 176 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmpmmmmm : Mat 1 := fromRows _
  [[459]]

private theorem verifyXmpmmmmm : charts Xmpmmmmm = 201 :=
  step Xmpmmmmm 68 575 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmmm : charts Xmpmmmm = 487 :=
  step Xmpmmmm 431 37 verifyXmpmmmmp verifyXmpmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmmm : charts Xmpmmm = 50 :=
  step Xmpmmm 162 668 verifyXmpmmmp verifyXmpmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpmm : charts Xmpmm = 604 :=
  step Xmpmm 863 764 verifyXmpmmp verifyXmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmpm : charts Xmpm = 234 :=
  step Xmpm 636 90 verifyXmpmp verifyXmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmp : charts Xmp = 622 :=
  step Xmp 438 440 verifyXmpp verifyXmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmm : Mat 6 := fromRows _
  [[90,485,9,414,525,607],
    [638,820,93,240,297,240],
    [134,308,120,640,651,364],
    [766,286,480,817,766,593],
    [520,298,447,270,517,1002],
    [990,701,387,696,636,364]]

private def Xmmp : Mat 5 := fromRows _
  [[236,673,686,497,231],
    [625,517,740,266,457],
    [306,626,470,538,462],
    [986,828,643,544,128],
    [769,278,727,668,524]]

private def Xmmpp : Mat 4 := fromRows _
  [[62,702,918,959],
    [153,721,586,598],
    [425,667,26,342],
    [372,451,571,81]]

private def Xmmppp : Mat 3 := fromRows _
  [[890,807,287],
    [688,752,375],
    [486,772,136]]

private def Xmmpppp : Mat 2 := fromRows _
  [[207,475],
    [607,805]]

private def Xmmppppp : Mat 1 := fromRows _
  [[64]]

private theorem verifyXmmppppp : charts Xmmppppp = 950 :=
  step Xmmppppp 326 993 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmppppm : Mat 1 := fromRows _
  [[576]]

private theorem verifyXmmppppm : charts Xmmppppm = 186 :=
  step Xmmppppm 675 458 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpppp : charts Xmmpppp = 206 :=
  step Xmmpppp 228 769 verifyXmmppppp verifyXmmppppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpppm : Mat 2 := fromRows _
  [[132,137],
    [862,138]]

private def Xmmpppmp : Mat 1 := fromRows _
  [[77]]

private theorem verifyXmmpppmp : charts Xmmpppmp = 126 :=
  step Xmmpppmp 608 624 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpppmm : Mat 1 := fromRows _
  [[854]]

private theorem verifyXmmpppmm : charts Xmmpppmm = 192 :=
  step Xmmpppmm 190 705 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpppm : charts Xmmpppm = 6 :=
  step Xmmpppm 789 647 verifyXmmpppmp verifyXmmpppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmppp : charts Xmmppp = 494 :=
  step Xmmppp 590 412 verifyXmmpppp verifyXmmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmppm : Mat 3 := fromRows _
  [[879,715,558],
    [209,48,343],
    [24,944,419]]

private def Xmmppmp : Mat 2 := fromRows _
  [[698,942],
    [420,734]]

private def Xmmppmpp : Mat 1 := fromRows _
  [[155]]

private theorem verifyXmmppmpp : charts Xmmppmpp = 192 :=
  step Xmmppmpp 304 819 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmppmpm : Mat 1 := fromRows _
  [[605]]

private theorem verifyXmmppmpm : charts Xmmppmpm = 243 :=
  step Xmmppmpm 338 720 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmppmp : charts Xmmppmp = 355 :=
  step Xmmppmp 843 857 verifyXmmppmpp verifyXmmppmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmppmm : Mat 2 := fromRows _
  [[95,748],
    [428,760]]

private def Xmmppmmp : Mat 1 := fromRows _
  [[284]]

private theorem verifyXmmppmmp : charts Xmmppmmp = 65 :=
  step Xmmppmmp 570 927 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmppmmm : Mat 1 := fromRows _
  [[188]]

private theorem verifyXmmppmmm : charts Xmmppmmm = 981 :=
  step Xmmppmmm 331 259 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmppmm : charts Xmmppmm = 569 :=
  step Xmmppmm 494 848 verifyXmmppmmp verifyXmmppmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmppm : charts Xmmppm = 745 :=
  step Xmmppm 219 362 verifyXmmppmp verifyXmmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpp : charts Xmmpp = 622 :=
  step Xmmpp 993 397 verifyXmmppp verifyXmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpm : Mat 4 := fromRows _
  [[144,955,82,272],
    [939,882,54,436],
    [267,401,554,829],
    [171,483,553,30]]

private def Xmmpmp : Mat 3 := fromRows _
  [[508,24,115],
    [69,236,857],
    [157,338,252]]

private def Xmmpmpp : Mat 2 := fromRows _
  [[877,439],
    [846,500]]

private def Xmmpmppp : Mat 1 := fromRows _
  [[77]]

private theorem verifyXmmpmppp : charts Xmmpmppp = 126 :=
  step Xmmpmppp 608 624 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmppm : Mat 1 := fromRows _
  [[622]]

private theorem verifyXmmpmppm : charts Xmmpmppm = 573 :=
  step Xmmpmppm 860 13 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmpp : charts Xmmpmpp = 617 :=
  step Xmmpmpp 362 220 verifyXmmpmppp verifyXmmpmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmpm : Mat 2 := fromRows _
  [[179,710],
    [647,93]]

private def Xmmpmpmp : Mat 1 := fromRows _
  [[624]]

private theorem verifyXmmpmpmp : charts Xmmpmpmp = 99 :=
  step Xmmpmpmp 381 860 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmpmm : Mat 1 := fromRows _
  [[732]]

private theorem verifyXmmpmpmm : charts Xmmpmpmm = 965 :=
  step Xmmpmpmm 223 911 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmpm : charts Xmmpmpm = 274 :=
  step Xmmpmpm 398 992 verifyXmmpmpmp verifyXmmpmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmp : charts Xmmpmp = 189 :=
  step Xmmpmp 785 404 verifyXmmpmpp verifyXmmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmm : Mat 3 := fromRows _
  [[658,581,929],
    [650,288,808],
    [223,462,368]]

private def Xmmpmmp : Mat 2 := fromRows _
  [[358,227],
    [812,490]]

private def Xmmpmmpp : Mat 1 := fromRows _
  [[252]]

private theorem verifyXmmpmmpp : charts Xmmpmmpp = 64 :=
  step Xmmpmmpp 674 201 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmmpm : Mat 1 := fromRows _
  [[587]]

private theorem verifyXmmpmmpm : charts Xmmpmmpm = 510 :=
  step Xmmpmmpm 719 260 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmmp : charts Xmmpmmp = 549 :=
  step Xmmpmmp 371 472 verifyXmmpmmpp verifyXmmpmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmmm : Mat 2 := fromRows _
  [[392,752],
    [982,88]]

private def Xmmpmmmp : Mat 1 := fromRows _
  [[933]]

private theorem verifyXmmpmmmp : charts Xmmpmmmp = 279 :=
  step Xmmpmmmp 861 380 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmpmmmm : Mat 1 := fromRows _
  [[927]]

private theorem verifyXmmpmmmm : charts Xmmpmmmm = 340 :=
  step Xmmpmmmm 573 389 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmmm : charts Xmmpmmm = 487 :=
  step Xmmpmmm 552 80 verifyXmmpmmmp verifyXmmpmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpmm : charts Xmmpmm = 238 :=
  step Xmmpmm 689 966 verifyXmmpmmp verifyXmmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmpm : charts Xmmpm = 832 :=
  step Xmmpm 842 882 verifyXmmpmp verifyXmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmp : charts Xmmp = 335 :=
  step Xmmp 430 541 verifyXmmpp verifyXmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmm : Mat 5 := fromRows _
  [[597,584,628,14,843],
    [258,764,1003,212,187],
    [964,788,859,907,289],
    [616,145,504,726,29],
    [181,627,637,510,743]]

private def Xmmmp : Mat 4 := fromRows _
  [[836,182,891,208],
    [400,967,331,344],
    [927,640,337,173],
    [349,808,607,746]]

private def Xmmmpp : Mat 3 := fromRows _
  [[217,784,640],
    [37,229,637],
    [532,919,863]]

private def Xmmmppp : Mat 2 := fromRows _
  [[855,695],
    [348,88]]

private def Xmmmpppp : Mat 1 := fromRows _
  [[640]]

private theorem verifyXmmmpppp : charts Xmmmpppp = 55 :=
  step Xmmmpppp 924 979 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmpppm : Mat 1 := fromRows _
  [[379]]

private theorem verifyXmmmpppm : charts Xmmmpppm = 647 :=
  step Xmmmpppm 932 670 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmppp : charts Xmmmppp = 785 :=
  step Xmmmppp 244 677 verifyXmmmpppp verifyXmmmpppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmppm : Mat 2 := fromRows _
  [[730,490],
    [296,931]]

private def Xmmmppmp : Mat 1 := fromRows _
  [[59]]

private theorem verifyXmmmppmp : charts Xmmmppmp = 556 :=
  step Xmmmppmp 185 87 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmppmm : Mat 1 := fromRows _
  [[440]]

private theorem verifyXmmmppmm : charts Xmmmppmm = 129 :=
  step Xmmmppmm 286 724 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmppm : charts Xmmmppm = 385 :=
  step Xmmmppm 911 609 verifyXmmmppmp verifyXmmmppmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmpp : charts Xmmmpp = 305 :=
  step Xmmmpp 162 668 verifyXmmmppp verifyXmmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmpm : Mat 3 := fromRows _
  [[330,744,625],
    [705,439,968],
    [396,985,131]]

private def Xmmmpmp : Mat 2 := fromRows _
  [[409,658],
    [732,880]]

private def Xmmmpmpp : Mat 1 := fromRows _
  [[35]]

private theorem verifyXmmmpmpp : charts Xmmmpmpp = 794 :=
  step Xmmmpmpp 981 920 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmpmpm : Mat 1 := fromRows _
  [[293]]

private theorem verifyXmmmpmpm : charts Xmmmpmpm = 926 :=
  step Xmmmpmpm 429 660 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmpmp : charts Xmmmpmp = 160 :=
  step Xmmmpmp 347 413 verifyXmmmpmpp verifyXmmmpmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmpmm : Mat 2 := fromRows _
  [[142,926],
    [801,584]]

private def Xmmmpmmp : Mat 1 := fromRows _
  [[555]]

private theorem verifyXmmmpmmp : charts Xmmmpmmp = 730 :=
  step Xmmmpmmp 49 530 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmpmmm : Mat 1 := fromRows _
  [[390]]

private theorem verifyXmmmpmmm : charts Xmmmpmmm = 260 :=
  step Xmmmpmmm 80 926 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmpmm : charts Xmmmpmm = 942 :=
  step Xmmmpmm 882 229 verifyXmmmpmmp verifyXmmmpmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmpm : charts Xmmmpm = 969 :=
  step Xmmmpm 189 963 verifyXmmmpmp verifyXmmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmp : charts Xmmmp = 372 :=
  step Xmmmp 921 980 verifyXmmmpp verifyXmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmm : Mat 4 := fromRows _
  [[606,142,768,225],
    [182,622,153,869],
    [503,654,935,722],
    [172,514,157,316]]

private def Xmmmmp : Mat 3 := fromRows _
  [[109,576,248],
    [661,646,996],
    [384,335,849]]

private def Xmmmmpp : Mat 2 := fromRows _
  [[65,900],
    [489,607]]

private def Xmmmmppp : Mat 1 := fromRows _
  [[268]]

private theorem verifyXmmmmppp : charts Xmmmmppp = 825 :=
  step Xmmmmppp 994 325 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmppm : Mat 1 := fromRows _
  [[352]]

private theorem verifyXmmmmppm : charts Xmmmmppm = 204 :=
  step Xmmmmppm 666 23 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmpp : charts Xmmmmpp = 167 :=
  step Xmmmmpp 902 741 verifyXmmmmppp verifyXmmmmppm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmpm : Mat 2 := fromRows _
  [[484,674],
    [305,752]]

private def Xmmmmpmp : Mat 1 := fromRows _
  [[609]]

private theorem verifyXmmmmpmp : charts Xmmmmpmp = 432 :=
  step Xmmmmpmp 746 78 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmpmm : Mat 1 := fromRows _
  [[153]]

private theorem verifyXmmmmpmm : charts Xmmmmpmm = 808 :=
  step Xmmmmpmm 819 312 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmpm : charts Xmmmmpm = 874 :=
  step Xmmmmpm 595 305 verifyXmmmmpmp verifyXmmmmpmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmp : charts Xmmmmp = 226 :=
  step Xmmmmp 743 327 verifyXmmmmpp verifyXmmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmm : Mat 3 := fromRows _
  [[656,479,326],
    [626,73,635],
    [25,454,202]]

private def Xmmmmmp : Mat 2 := fromRows _
  [[793,630],
    [789,529]]

private def Xmmmmmpp : Mat 1 := fromRows _
  [[119]]

private theorem verifyXmmmmmpp : charts Xmmmmmpp = 975 :=
  step Xmmmmmpp 597 419 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmmpm : Mat 1 := fromRows _
  [[704]]

private theorem verifyXmmmmmpm : charts Xmmmmmpm = 813 :=
  step Xmmmmmpm 853 122 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmmp : charts Xmmmmmp = 393 :=
  step Xmmmmmp 535 916 verifyXmmmmmpp verifyXmmmmmpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmmm : Mat 2 := fromRows _
  [[464,345],
    [713,1006]]

private def Xmmmmmmp : Mat 1 := fromRows _
  [[477]]

private theorem verifyXmmmmmmp : charts Xmmmmmmp = 506 :=
  step Xmmmmmmp 19 354 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def Xmmmmmmm : Mat 1 := fromRows _
  [[697]]

private theorem verifyXmmmmmmm : charts Xmmmmmmm = 530 :=
  step Xmmmmmmm 863 764 Anchor.empty Anchor.empty
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmmm : charts Xmmmmmm = 569 :=
  step Xmmmmmm 447 778 verifyXmmmmmmp verifyXmmmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmmm : charts Xmmmmm = 150 :=
  step Xmmmmm 966 533 verifyXmmmmmp verifyXmmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmmm : charts Xmmmm = 7 :=
  step Xmmmm 379 502 verifyXmmmmp verifyXmmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmmm : charts Xmmm = 23 :=
  step Xmmm 518 601 verifyXmmmp verifyXmmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXmm : charts Xmm = 156 :=
  step Xmm 377 975 verifyXmmp verifyXmmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyXm : charts Xm = 25 :=
  step Xm 211 359 verifyXmp verifyXmm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem verifyX : charts X = 553 :=
  step X 890 523 verifyXp verifyXm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prod : charts X = 553 := verifyX

theorem every_chart (s : Fin 8 → Bool) :
    IsUnit (1 + Proxy.signs K s * X) ∧ IsUnit (1 + Proxy.signs K s * Y) :=
  both_signs (n:=7) X Y xy verifyX s

end SU8.AnchorData
