import Diagonal
namespace Cross
variable {s : Bool} {a h k q x r t : Int}

theorem beyond (l : 1 ≤ q) (e : eligible a q x)
    (u : W a q x+2*(q+1) ≤ t) :
    q*a < t*(t-1-q) := by
  have ⟨_,_,_,_⟩ := e
  unfold W D at u
  have g := Int.mul_le_mul_of_nonneg_right (show x ≤ t by omega)
    (show 0 ≤ t-1-q by omega)
  have f := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x by omega)
    (show 0 ≤ t-x by omega)
  rw [Int.one_mul] at f
  have z : x*(t-1-q) = x*(x-1-q)+x*(t-x) := by
    rw [← Int.mul_add];congr 1;omega
  omega

theorem rootCap (ha : 128 ≤ a) (e : r*r ≤ a) : 8*r ≤ a := by
  by_cases u : r ≤ 8
  · omega
  have := Int.mul_le_mul_of_nonneg_right (show 8 ≤ r by omega) (show 0 ≤ r by omega)
  omega

theorem gapCore (ha : 128 ≤ a) (l : 1 ≤ q) (u : 8*q ≤ a) (e : eligible a q x)
    (b : W a q x+3 ≤ r) (sq : r*r ≤ a) : False := by
  have s := beyond l e (t:=r+2*q-1) (by omega)
  rw [show r+2*q-1-1-q = r+(q-2) by omega, show r+2*q-1=r+(2*q-1) by omega,
    Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_sub r,Int.sub_mul _ 1 r,Int.one_mul,
    Int.mul_assoc 2,Int.mul_comm q r] at s
  by_cases f : q=1
  · subst q
    simp only [Int.one_mul, Int.mul_one,show (1:Int)-2 = -1 by decide, Int.mul_neg_one,
      show (2:Int)*1-1=1 by decide,Int.mul_comm r 2] at s
    omega
  have c := rootCap ha sq
  have t := Int.mul_le_mul_of_nonneg_right
    (show 3*r+2*q ≤ a by omega) (show 0 ≤ q-1 by omega)
  have v := Int.mul_le_mul (show 2*q-1 ≤ 2*q by omega) (show q-2 ≤ q-1 by omega)
    (show 0 ≤ q-2 by omega) (show 0 ≤ 2*q by omega)
  rw [Int.add_mul,Int.mul_assoc 3,Int.mul_sub r,Int.mul_one,Int.mul_sub a,Int.mul_one,Int.mul_comm a q] at t
  omega

theorem gap (ha : 128 ≤ a) (l : 1 ≤ q) (u : 8*q ≤ a) (e : eligible a q x) :
    0 < W a q x+3 ∧ a < (W a q x+3)*(W a q x+3) := by
  constructor
  · apply Int.lt_of_not_ge;intro h;exact gapCore ha l u e h (by omega)
  · apply Int.lt_of_not_ge;exact gapCore ha l u e (Int.le_refl _)

theorem cut (ha : 4194304 ≤ a) (sq : r*r ≤ a) (pos : 0 ≤ r)
    (l : 65 ≤ q) (u : 8*q ≤ a) (e : eligible a q x) : 8*r < W a q x := by
  apply Int.lt_of_not_ge;intro w
  have b := beyond (by omega : 1 ≤ q) e (t:=8*r+2*(q+1)) (by omega)
  rw [show 8*r+2*(q+1)-1-q = 8*r+(q+1) by omega,
    Int.add_mul,Int.mul_add (8*r),Int.mul_add (2*(q+1)),swap4 8 r 8,swap4 2 (q+1) 8,Int.mul_comm (q+1) r,
    Int.mul_assoc 8 r (q+1),Int.mul_assoc 2 (q+1) (q+1)] at b
  have c : 2048*r ≤ a := by
    by_cases z : r ≤ 2048
    · omega
    have := Int.mul_le_mul_of_nonneg_right (show 2048 ≤ r by omega) pos;omega
  have t : (24*r+2*(q+1))*(q+1) ≤ a*(q-64) := by
    have w' : 0 ≤ 24*r+2*(q+1) := by omega
    by_cases z : q ≤ 128
    · have := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ 66*(q-64) by omega) w'
      rw [← Int.mul_assoc] at this
      exact Int.le_trans this (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
    · have := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ 3*(q-64) by omega) w'
      rw [← Int.mul_assoc] at this
      exact Int.le_trans this (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  rw [Int.add_mul,Int.mul_assoc 24,Int.mul_assoc 2,Int.mul_sub a,Int.mul_comm a q] at t
  omega

theorem shortList (ha : 4194304 ≤ a) (da : 2 ∣ a) (u : 8*q ≤ a)
    (e : eligible a q x) (d : Best s a (H a x) (K a q x)) : q ≤ 64 := by
  have small : 128 ≤ a := by omega
  obtain ⟨i,j,r,c⟩ := families small da
  have z : Adj a i j := ⟨c.evenH,c.evenK,c.hLo,c.kLo,Int.le_of_lt c.hHi,Int.le_of_lt c.kHi,c.cross⟩
  have g := Int.lt_of_le_of_lt (Int.le_trans (cornerEst small d.toAdj s).1 (d.minimal i j z))
    (cornerEst small z s).2
  have f := Int.lt_of_mul_lt_mul_right g (Int.mul_nonneg (by omega) (by omega))
  rw [corner] at f
  unfold B at f
  have := c.small
  apply Int.le_of_not_gt
  intro bad
  have := cut ha c.sq c.pos (by omega) u e
  omega

#print axioms gap
#print axioms shortList
end Cross
