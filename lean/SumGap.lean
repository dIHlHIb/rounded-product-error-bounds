import Cross
import Mesh
namespace Cross
open Binary
variable {p j : Nat} {a b x h k m n t : Int}

theorem apos (j : Nat) : 0 < A j := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
theorem apow (j : Nat) : A j = (2:Int)^j := by simp [A,Int.natCast_pow]
theorem aadd (p j : Nat) : A (p+j) = A p*A j := by simp [A,Nat.pow_add]
theorem size (hp : 7 ≤ p) : 128 ≤ A p := by
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) hp)
theorem four (hp : 7 ≤ p) : 4 ∣ A p :=
  Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show 2 ≤ p by omega))

theorem sep {d z : Int} (hd : 0 < d) (dv : d ∣ z) (pos : 0 < z) : d ≤ z := by
  have := Nat.le_of_dvd (show 0 < z.natAbs by omega) (Int.natAbs_dvd_natAbs.mpr dv)
  omega

theorem coarse (w : Word p x) (l : A p*A j ≤ 2*(x.natAbs:Int)) : A j ∣ x := by
  apply grid_weaken (word_grid w)
  apply Nat.le_of_not_gt; intro bad
  have e := Nat.pow_le_pow_right (n:=2) (by decide) (show p+shift p x+1 ≤ p+j by omega)
  have c := ceiling p x
  rw [← aadd] at l
  rw [Nat.pow_succ] at e
  unfold A at l
  omega

theorem gapOne (ha : 128 ≤ A p) (w : Word p a) (v : Word p b)
    (hx : A p < x) (odd : x % 2 = 1)
    (la : b ≤ a) (l : x*A (p+j) < a+b) :
    x*A (p+j)+A j ≤ a+b := by
  let T := A (p+j)
  have pt : 0 < T := apos _
  have pj := apos j
  have xt := Int.mul_lt_mul_of_pos_right hx pt
  have big := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt pj)
  rw [← aadd] at big
  change x*T < a+b at l
  have da : T ∣ a := coarse w (by change A p*T ≤ _; omega)
  have dx : T ∣ x*T := Int.dvd_mul_left _ _
  have ne : a ≠ x*T := by
    intro e
    have d : A (p+j+1) ∣ a := coarse w (by
      rw [aadd (p+j) 1,show A 1 = 2 by decide,← Int.mul_assoc]
      change A p*T*2 ≤ _
      omega)
    obtain ⟨r,g⟩ := d
    rw [aadd (p+j) 1,show A 1 = 2 by decide,e,Int.mul_assoc, Int.mul_comm x] at g
    have : x = 2*r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt pt) g
    omega
  by_cases e : x*T + A j ≤ a+b
  · exact e
  have d : A j ∣ b := by
    apply coarse v
    rw [← aadd]
    rcases Int.lt_or_gt_of_ne ne with u|u
    · have := sep pt (Int.dvd_sub dx da) (by omega)
      unfold T at *
      omega
    · have := sep pt (Int.dvd_sub da dx) (by omega)
      unfold T at *
      omega
  have dr : A j ∣ T := by rw [show T = _ from aadd p j]; exact Int.dvd_mul_left _ _
  have := sep pj (Int.dvd_sub (Int.dvd_add (Int.dvd_trans dr da) d) (Int.dvd_trans dr dx)) (by omega)
  omega

theorem gapSum (hp : 7 ≤ p) (w : Word p a) (v : Word p b)
    (hx : A p < x) (odd : x % 2 = 1) (l : x*A (p+j) < a+b) :
    x*A (p+j)+A j ≤ a+b := by
  rcases Int.le_total b a with e|e
  · exact gapOne (size hp) w v hx odd e l
  · rw [Int.add_comm a] at l ⊢
    exact gapOne (size hp) v w hx odd e l

example : 129*A (7+0)+A 0 ≤ 16640+(-127) :=
  gapSum (p:=7) (j:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
#print axioms gapSum
end Cross
