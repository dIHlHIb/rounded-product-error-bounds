import Binary
namespace Cross
open Binary

-- Nearest even integer to sqrt(A), defined by the consecutive odd squares.
private theorem bracketNat (n : Nat) :
    ∃ l : Int, 2 ∣ l ∧ 2 ≤ l ∧ (l-1)*(l-1) ≤ (n:Int)+1 ∧ (n:Int)+1 < (l+1)*(l+1) := by
  induction n with
  | zero => exact ⟨2, by decide⟩
  | succ n ih =>
    obtain ⟨l, d, b, lo, hi⟩ := ih
    by_cases h : (n:Int)+2 < (l+1)*(l+1)
    · exact ⟨l, d, b, by omega, by omega⟩
    · refine ⟨l+2, Int.dvd_add d (by decide), by omega, ?_, ?_⟩
      · rw [show l+2-1 = l+1 by omega]; omega
      · have pos := Int.mul_pos (show 0 < l by omega) (show 0 < l by omega)
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at *; omega

private theorem bracket {A : Int} (ha : 128 ≤ A) :
    ∃ l : Int, 2 ∣ l ∧ 12 ≤ l ∧ 8*l+8 < A ∧ l*l-2*l+1 ≤ A ∧ A < l*l+2*l+1 := by
  obtain ⟨l, d, b, lo, hi⟩ := bracketNat (A-1).toNat
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_sub] at lo hi
  have h : 12 ≤ l := by
    have ⟨t,ht⟩ := d
    by_cases e : l ≤ 10
    · have := Int.mul_le_mul e e (by omega) (by omega); omega
    · omega
  have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ l by omega)
  exact ⟨l,d,h,by omega,by omega,by omega⟩

structure Cell (A h k r : Int) : Prop where
  evenH : 2 ∣ h
  evenK : 2 ∣ k
  hLo : A+2 ≤ h
  hHi : h < 2*A
  kLo : A+2 ≤ k
  kHi : k < 2*A
  pos : 0 ≤ r
  sq : r*r ≤ A
  gap : 8*r+2 < A
  cross : 2*A*A+2*A < h*k
  top : h*k < 2*A*A+6*A
  small : (h-1)*(k-1)+4 ≤ 2*A*A-A+1+8*r

-- Use 2A ≤ 2l²+3l for the switch. This slightly changes the cut
-- in §3 and keeps all comparisons integral.
private theorem families {A : Int} (ha : 128 ≤ A) (da : 2 ∣ A) :
    ∃ h k r : Int, Cell A h k r := by
  obtain ⟨l,d,b,big,lo,hi⟩ := bracket ha
  have dl := Int.dvd_mul_right (2:Int) l
  have dA := Int.dvd_mul_right (2:Int) A
  by_cases e : 2*A ≤ 2*(l*l)+3*l
  · have f : (A+l)*(2*A-2*l+4) = 2*A*A + 4*A - 2*(l*l) + 4*l := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have g : (A+l-1)*(2*A-2*l+4-1) = 2*A*A + A - 2*(l*l) + 5*l - 3 := by
      rw [Int.sub_mul, Int.mul_sub, f, Int.mul_one, Int.one_mul]; omega
    have dh := Int.dvd_add da d
    have dk := Int.dvd_add (Int.dvd_sub dA dl) (show (2:Int) ∣ 4 by decide)
    by_cases lt : l*l ≤ A
    · exact ⟨A+l,2*A-2*l+4,l,dh,dk,by omega,by omega,by omega,by omega,
        by omega,lt,by omega,by omega,by omega,by omega⟩
    · have low : (l-1)*(l-1) ≤ A := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
      exact ⟨A+l,2*A-2*l+4,l-1,dh,dk,by omega,by omega,by omega,by omega,
        by omega,low,by omega,by omega,by omega,by omega⟩
  · have f : (A+2*l+4)*(2*A-4*l+2) = 2*A*A + 10*A - 8*(l*l) - 12*l + 8 := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, show (2:Int)*2=4 by decide, show (2:Int)*4=8 by decide]
      omega
    have g : (A+2*l+4-1)*(2*A-4*l+2-1) = 2*A*A + 7*A - 8*(l*l) - 10*l + 3 := by
      rw [Int.sub_mul, Int.mul_sub, f, Int.mul_one, Int.one_mul]; omega
    have dh := Int.dvd_add (Int.dvd_add da dl) (show (2:Int) ∣ 4 by decide)
    have dk := Int.dvd_add (Int.dvd_sub dA (Int.dvd_trans (by decide : (2:Int) ∣ 4) (Int.dvd_mul_right 4 l)))
      (show (2:Int) ∣ 2 by decide)
    exact ⟨A+2*l+4,2*A-4*l+2,l,dh,dk,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega⟩

#print axioms families

theorem nearest {x y d : Int} (hd : 0 < d) (div : d ∣ y)
    (lo : -d < 2*(x-y)) (hi : 2*(x-y) < d) (t : Tie) :
    grid t d.toNat x = y := by
  have h := grid_err t (show 0 < d.toNat by omega) x
  have dd := grid_dvd t d.toNat x
  rw [Int.toNat_of_nonneg (by omega)] at dd
  obtain ⟨z,hz⟩ := Int.dvd_sub dd div
  rcases Int.lt_trichotomy z 0 with e|e|e
  · have := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.le_of_lt hd)
    rw [Int.mul_neg_one] at this; omega
  · rw [e, Int.mul_zero] at hz; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt hd)
    rw [Int.mul_one] at this; omega

def A (p : Nat) : Int := ↑(2^p : Nat)

theorem roundCell {p k : Nat} {x y : Int}
    (lo : A p * A k ≤ x) (hi : x < 2*(A p*A k))
    (dy : (2*A k) ∣ y)
    (b : -(A k) < x-y ∧ x-y < A k) (t : Tie) :
    rnWith t p x = y := by
  have hk : 0 < A k := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hp : 0 < A p := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hx := Int.mul_pos hp hk
  have he : A p*A k = ↑(2^(p+k):Nat) := by unfold A; rw [Nat.pow_add, Int.ofNat_mul]
  rw [he] at hx lo hi
  have hs := shift_binade (p:=p) (k:=k) (x:=x) (by omega) (by rw [Nat.pow_succ]; omega)
  have d : (2*A k).toNat = 2^(k+1) := by
    unfold A; rw [Nat.pow_succ]; omega
  unfold rnWith
  rw [hs, ← d]
  exact nearest (by omega) dy (by omega) (by omega) t

theorem roundedFactors {p : Nat} {h : Int} (ha : 128 ≤ A p)
    (b : A p+2 ≤ h) (u : h < 2*A p) (d : 2 ∣ h) :
    Word p (h*A p) ∧ Word p (1-A p) ∧
    ∀ t, rnWith t p (h*A p+(1-A p)) = h*A p := by
  have l := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ A p by omega)
  have v := Int.mul_lt_mul_of_pos_right u (show 0 < A p by omega)
  rw [Int.add_mul] at l
  rw [Int.mul_assoc] at v
  have div : 2*A p ∣ h*A p := by
    obtain ⟨q,e⟩ := d
    exact ⟨q, by rw [e, Int.mul_right_comm]⟩
  exact ⟨roundCell (k:=p) (by omega) v div (by omega) even,
    rn_small _ (by unfold A at ha ⊢; omega),
    fun t => roundCell (k:=p) (by omega) (by omega) div (by omega) t⟩

#print axioms roundedFactors

private theorem productBounds {a h k r : Int} (ha : 128 ≤ a) (c : Cell a h k r) :
    let N := (h*a + (1-a))*(k*a + (1-a))
    let Q := a*a
    Q*Q ≤ N ∧ N < 2*Q*Q ∧
      (5*a-1-8*r)*Q < (2*Q+4*a)*Q - N := by
  have pa : 0 < a := by omega
  have pos := Int.mul_pos pa pa
  have l := Int.mul_le_mul_of_nonneg_right c.hLo (Int.le_of_lt pa)
  have v := Int.mul_le_mul_of_nonneg_right c.kLo (Int.le_of_lt pa)
  rw [Int.add_mul] at l v
  have lower := Int.mul_le_mul (show a*a ≤ h*a + (1-a) by omega)
    (show a*a ≤ k*a + (1-a) by omega) (by omega) (by omega)
  have e : (h*a+(1-a))*(k*a+(1-a)) =
      (h-1)*(k-1)*(a*a) + ((h-1)*a + (k-1)*a + 1) := by
    rw [show h*a+(1-a) = (h-1)*a+1 by rw [Int.sub_mul, Int.one_mul]; omega,
        show k*a+(1-a) = (k-1)*a+1 by rw [Int.sub_mul, Int.one_mul]; omega]
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul,
      Int.mul_assoc (h-1) a, Int.mul_left_comm a (k-1), ← Int.mul_assoc (h-1) (k-1)]
    omega
  have t := Int.mul_lt_mul_of_pos_right c.hHi pa
  have u := Int.mul_lt_mul_of_pos_right c.kHi pa
  rw [Int.mul_assoc] at t u
  rw [Int.sub_mul h 1 a, Int.sub_mul k 1 a, Int.one_mul] at e
  have sm := c.small
  rw [Int.mul_assoc 2] at sm
  have ub := Int.mul_le_mul_of_nonneg_right sm (Int.le_of_lt pos)
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul (2*(a*a)) a, Int.one_mul] at ub
  have lim := Int.mul_lt_mul_of_pos_right c.gap pos
  rw [Int.add_mul] at lim
  dsimp only
  refine ⟨lower, by omega, ?_⟩
  rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.add_mul, Int.mul_assoc 5, Int.mul_assoc 4]
  omega

private theorem mulRound {p : Nat} {h k r : Int} (ha : 128 ≤ A p) (da : 2 ∣ A p)
    (c : Cell (A p) h k r) (t : Tie) :
    let a := A p
    rnWith t p ((h*a)*(k*a)) = (2*(a*a)+4*a)*(a*a) := by
  let a := A p
  let m := p+p+p+1
  have pa : 0 < a := by unfold a; omega
  have pos := Int.mul_pos pa pa
  have eq : A m = 2*a*(a*a) := by
    unfold m a A
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul,
        Int.ofNat_two, Int.mul_comm _ 2, Int.mul_comm _ (↑(2^p:Nat) : Int), Int.mul_assoc 2]
  have d : 2*A m ∣ (2*(a*a)+4*a)*(a*a) := by
    obtain ⟨w,hw⟩ := da
    change a = 2*w at hw
    refine ⟨w+1, ?_⟩
    rw [eq, Int.mul_add, Int.mul_one, Int.add_mul,
      show 2*(2*a*(a*a)) = 4*a*(a*a) by
        rw [← Int.mul_assoc 2 (2*a), ← Int.mul_assoc 2 2, show (2:Int)*2 = 4 by decide],
      Int.mul_right_comm (4*a), Int.mul_assoc 4 a w,
      show 4*(a*w) = 2*(a*a) by
        rw [show 4 = (2:Int)*2 by decide, Int.mul_assoc 2 2, Int.mul_left_comm 2 a w, ← hw]]
  have f : a*A m = 2*(a*a)*(a*a) := by
    rw [eq, ← Int.mul_assoc a, Int.mul_left_comm a 2]
  have e : (h*a)*(k*a) = (h*k)*(a*a) := by
    rw [Int.mul_assoc, Int.mul_left_comm a k, ← Int.mul_assoc]
  have lo := Int.mul_lt_mul_of_pos_right c.cross pos
  have hi := Int.mul_lt_mul_of_pos_right c.top pos
  change (2*a*a+2*a)*(a*a) < h*k*(a*a) at lo
  change h*k*(a*a) < (2*a*a+6*a)*(a*a) at hi
  rw [Int.add_mul, Int.mul_assoc 2 a a, Int.mul_assoc (2:Int) a (a*a)] at lo
  rw [Int.add_mul, Int.mul_assoc 2 a a, Int.mul_assoc (6:Int) a (a*a)] at hi
  have big := Int.mul_le_mul_of_nonneg_right (show 128 ≤ a from ha) (Int.le_of_lt pa)
  have big' := Int.mul_le_mul_of_nonneg_right big (Int.le_of_lt pos)
  rw [Int.mul_assoc 128] at big'
  have good := Int.mul_pos pa pos
  dsimp only
  apply roundCell (k:=m) _ _ d _ t
  all_goals
    try rw [e, f]
    try rw [e, eq, Int.add_mul, Int.mul_assoc 4 a, Int.mul_assoc 2 a]
    try rw [Int.mul_assoc 2 (a*a)] at lo hi ⊢
    omega

#print axioms mulRound

def computed (t : Tie) (p : Nat) (m n : Int) : Int :=
  rnWith t p (rnWith t p m * rnWith t p n)

/-- Theorem 1, four p-bit words on grid 2^-p. The exact product is on
grid 2^(-2p), in the binade [A²,2A²) in real units, so its ulp is 2A,
or 2A³ on this grid. The strict lower bound is cleared of denominators.
The witness r ≤ √A makes the error bound at least as strong as stated. -/
theorem conjecture {p : Nat} (hp : 7 ≤ p) :
    ∃ a b c d r : Int, Word p a ∧ Word p b ∧ Word p c ∧ Word p d ∧
      0 ≤ r ∧ r*r ≤ A p ∧
      let Q := A p*A p
      let N := (a+b)*(c+d)
      Q*Q ≤ N ∧ N < 2*Q*Q ∧
      ∀ t : Tie, (5*A p-1-8*r)*Q < computed t p (a+b) (c+d) - N := by
  have ha : 128 ≤ A p := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have da : 2 ∣ A p := by
    apply Int.natAbs_dvd_natAbs.mp
    exact Nat.pow_dvd_pow 2 (show 1 ≤ p by omega)
  obtain ⟨h,k,r,w⟩ := families ha da
  obtain ⟨wh,wb,rh⟩ := roundedFactors ha w.hLo w.hHi w.evenH
  obtain ⟨wk,_,rk⟩ := roundedFactors ha w.kLo w.kHi w.evenK
  obtain ⟨l,u,err⟩ := productBounds ha w
  refine ⟨_,_,_,_,r,wh,wb,wk,wb,w.pos,w.sq,l,u,?_⟩
  intro t
  unfold computed
  rw [rh t, rk t, mulRound ha da w t]
  exact err

-- Last paragraph of §5. Factors here are already integers.
#eval computed even 53 (9007199419123468-1) (18014398180717040-1) == 2^107+2^55
theorem binary64 : computed even 53 (9007199419123468-1) (18014398180717040-1) =
    2^107+2^55 := by decide +kernel

#print axioms conjecture
#print axioms binary64
end Cross
