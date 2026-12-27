import RealFactors
namespace Cross
open Binary
variable {p start j : Nat} {h k a b x y : Int}

-- Numerator in units of 1/(2A³) ulp. Both comparisons must hold
-- on a whole tail of the sequence of upper endpoints.
def RealBound (m n : Factor p start) (z g : Int) : Prop :=
  ∃ i, start ≤ i ∧ ∀ j, i ≤ j →
    let X := m.ticks j*n.ticks j
    let Y := z*(A (p+j)*A (p+j))
    let G := g*(A j*A j)
    (Large m n → Y-X ≤ 2*G ∧ X-Y ≤ 2*G) ∧
    (¬Large m n → Y-X ≤ G ∧ X-Y ≤ G)

theorem realUpper (hp : 7 ≤ p) (d : Best false (A p) a b) (m n : Factor p start) :
    ∃ h k, Stable m h ∧ Stable n k ∧ RealBound m n (rn p (h*k)) (gain false (A p) a b) := by
  obtain ⟨h,i,u,e⟩ := stabilizes hp m
  obtain ⟨k,l,v,f⟩ := stabilizes hp n
  refine ⟨h,k,⟨i,u,e⟩,⟨l,v,f⟩,?_⟩
  have g : ∃ w, start ≤ w ∧ (¬Large m n →
      ∀ j, w ≤ j → m.ticks j*n.ticks j < B (A p)*(A (p+j)*A (p+j))) := by
    by_cases t : Large m n
    · exact ⟨start,Nat.le_refl _,fun r => False.elim (r t)⟩
    · apply Classical.byContradiction
      intro no
      apply t
      intro j sj
      apply Int.le_of_not_gt
      intro bad
      exact no ⟨j,sj,fun _ _ => smallStays m n sj bad⟩
  obtain ⟨w,sw,g⟩ := g
  refine ⟨max w (max i l),by omega,?_⟩
  intro j sj
  have r := upper hp d (m.norm j (by omega)) (n.norm j (by omega))
  unfold Holds Bound at r
  rw [scaleOut hp (e j (by omega)) (f j (by omega))] at r
  constructor
  · intro big
    rw [if_neg (Int.not_lt.mpr (big j (by omega)))] at r;exact r
  · intro small
    rw [if_pos (g small j (by omega))] at r;exact r

theorem dyad (d : Input false p start x) :
    ∃ m : Factor p start, ∀ j, start ≤ j → m.ticks j = x*A (j-start) := by
  let t := fun j => x*A (j-start)
  have e : ∀ j, start ≤ j → t (j+1) = 2*t j := by
    intro j sj
    unfold t
    rw [show j+1-start = j-start+1 by omega, twiceA, Int.mul_left_comm]
  refine ⟨⟨t,?_,fun j sj => by rw [e j sj];omega,
    fun j sj => ⟨j,Nat.le_refl _,e j sj⟩⟩,fun _ _ => rfl⟩
  intro j sj
  have q : A (p+j) = A (p+start)*A (j-start) := by
    rw [← aadd];congr 1; omega
  have l := Int.mul_le_mul_of_nonneg_right d.1 (Int.le_of_lt (apos (j-start)))
  have u := Int.mul_lt_mul_of_pos_right d.2.1 (apos (j-start))
  rw [Int.mul_assoc] at l
  rw [Int.mul_assoc,Int.mul_assoc (A p)] at u
  unfold Input t
  rw [q]
  exact ⟨l,u,by simp⟩

theorem liftComputed (hp : 7 ≤ p) (j : Nat) (x y : Int) :
    computed even p (x*A j) (y*A j) = computed even p x y*(A j*A j) := by
  have z : ∀ t, rn p (t*A j) = rn p t*A j := by
    intro t;rw [apow,rn_scale (by omega)]
  exact scaleOut hp (z x) (z y)

theorem huge (c : Int) : ∃ j, 1 ≤ j ∧ c < A j := by
  have b : ∀ j : Nat, (j:Int) < A j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [twiceA];omega
  exact ⟨c.toNat+1,by omega,by have := b (c.toNat+1);omega⟩

-- Strictly beats the requested rational by a uniform positive margin.
def Above (m n : Factor p start) (q d : Int) : Prop :=
  ¬ Large m n ∧ ∀ j, start ≤ j →
    (2*q+1)*(A j*A j) ≤ 2*d*(computed even p (m.ticks j) (n.ticks j)-m.ticks j*n.ticks j)

theorem realLower (hp : 7 ≤ p) (b : Best false (A p) h k)
    (q d : Int) (pd : 0 < d) (lt : q < d*gain false (A p) h k) :
    ∃ start, ∃ m n : Factor p start, Above m n q d := by
  obtain ⟨i,pi,hi⟩ := huge (2*d*(4*A p*A p))
  obtain ⟨x,y,u,v,l,r⟩ := approach hp b i pi
  obtain ⟨m,e⟩ := dyad u
  obtain ⟨n,f⟩ := dyad v
  refine ⟨i,m,n,?_,?_⟩
  · intro big
    have t := big i (Nat.le_refl _)
    rw [e i (Nat.le_refl _),f i (Nat.le_refl _),Nat.sub_self,show A 0=1 by decide,
      Int.mul_one,Int.mul_one] at t; omega
  have z : (2*q+1)*(A i*A i) ≤ 2*d*(computed even p x y-x*y) := by
    have t := Int.mul_lt_mul_of_pos_right hi (apos i)
    have g := Int.mul_lt_mul_of_pos_left r (show 0 < 2*d by omega)
    have w := Int.mul_le_mul_of_nonneg_right
      (show 2*q+1 ≤ 2*d*gain false (A p) h k - 1 by rw [Int.mul_assoc];omega)
      (Int.le_of_lt (Int.mul_pos (apos i) (apos i)))
    rw [Int.sub_mul,Int.one_mul, Int.mul_assoc (2*d)] at w
    rw [aadd p i, Int.mul_add,← Int.mul_assoc (4*A p),← Int.mul_assoc (2*d) (4*A p*A p)] at g
    omega
  intro j sj
  have a : A j = A i*A (j-i) := by rw [← aadd];congr 1;omega
  rw [e j sj, f j sj, liftComputed hp, regroup x y, ← Int.sub_mul, a,regroup,
    ← Int.mul_assoc, ← Int.mul_assoc (2*d)]
  exact Int.mul_le_mul_of_nonneg_right z (Int.le_of_lt (Int.mul_pos (apos _) (apos _)))

#print axioms realUpper
#print axioms realLower
end Cross
