import Attain
namespace Cross
open Binary

-- At level j, ticks j is the ceiling in units 1/A(p+j).
-- A stream can start arbitrarily late. The last field rules out an
-- eventually constant lower endpoint of the half-open intervals.
structure Factor (p start : Nat) where
  ticks : Nat → Int
  norm : ∀ j, start ≤ j → Input false p j (ticks j)
  step : ∀ j, start ≤ j → 2*ticks j-1 ≤ ticks (j+1) ∧ ticks (j+1) ≤ 2*ticks j
  canonical : ∀ j, start ≤ j → ∃ k, j ≤ k ∧ ticks (k+1) = 2*ticks k

variable {p start j i : Nat} {h k x y t : Int}

theorem twiceA (j : Nat) : A (j+1) = 2*A j := by rw [aadd,show A 1=2 by decide];omega

theorem descending (pt : 0 < t) (u : Near t x h) (v : Near (2*t) y k)
    (d : y ≤ 2*x) : k ≤ h := by
  have e := v.lo
  rw [Int.mul_left_comm] at e
  have f := u.hi
  have := Int.le_of_mul_le_mul_right
    (show (k-1)*t ≤ (h+1)*t by omega) pt
  have := u.evenH
  have := v.evenH
  by_cases w : k ≤ h
  · exact w
  have a : k-1=h+1 := by omega
  rw [a] at e
  have := u.tie (.inr (by omega))
  have := v.tie (.inl (by rw [Int.mul_left_comm, a];omega))
  omega

def Stable (m : Factor p start) (h : Int) : Prop :=
  ∃ i, start ≤ i ∧ ∀ j, i ≤ j → rn p (m.ticks j) = h*A (p+j)

theorem stabilizes (hp : 7 ≤ p) (m : Factor p start) :
    ∃ h, Stable m h := by
  have reduce : ∀ n : Nat, ∀ i h, start ≤ i → Near (A (p+i)) (m.ticks i) h →
      h ≤ (n:Int) → ∃ k, Stable m k := by
    intro n
    induction n with
    | zero =>
      intro i h hi u b
      have := between hp (m.norm i hi).1 (m.norm i hi).2.1 u
      have := apos p;omega
    | succ n ih =>
      intro i h hi u b
      by_cases e : ∀ j, i ≤ j → Near (A (p+j)) (m.ticks j) h
      · refine ⟨h,i,hi,?_⟩
        intro j hj
        have d := m.norm j (Nat.le_trans hi hj)
        exact rounds d.1 d.2.1 (e j hj)
      · apply Classical.byContradiction
        intro no
        apply e
        intro j hj
        induction hj with
        | refl => exact u
        | @step j hj v =>
          have sj := Nat.le_trans hi hj
          have sj' := Nat.le_succ_of_le sj
          have d := m.norm (j+1) sj'
          obtain ⟨k,_,q⟩ := normalized d.1 d.2.1
          have q' := q
          rw [← Nat.add_assoc,twiceA] at q'
          have := descending (apos _) v q' (m.step j sj).2
          by_cases w : k=h
          · rw [← w];exact q
          · exact False.elim (no (ih (j+1) k sj' q (by omega)))
  have d := m.norm start (Nat.le_refl _)
  obtain ⟨h,_,q⟩ := normalized d.1 d.2.1
  exact reduce h.toNat start h (Nat.le_refl _) q (by omega)

def Large (m n : Factor p start) : Prop :=
  ∀ j, start ≤ j → B (A p)*(A (p+j)*A (p+j)) ≤ m.ticks j*n.ticks j

theorem smallStays (m n : Factor p start) (si : start ≤ i)
    (e : m.ticks i*n.ticks i < B (A p)*(A (p+i)*A (p+i))) (ij : i ≤ j) :
    m.ticks j*n.ticks j < B (A p)*(A (p+j)*A (p+j)) := by
  induction ij with
  | refl => exact e
  | @step j hj ih =>
    have sj := Nat.le_trans si hj
    have u := (m.norm j sj).1
    have v := (n.norm (j+1) (Nat.le_succ_of_le sj)).1
    have := Int.mul_pos (apos p) (apos (p+j))
    have := Int.mul_pos (apos p) (apos (p+(j+1)))
    have r := Int.mul_le_mul (m.step j sj).2 (n.step j sj).2 (by omega) (by omega)
    rw [Int.mul_assoc 2,Int.mul_left_comm (m.ticks j),← Int.mul_assoc 2 2] at r
    rw [Nat.succ_eq_add_one,← Nat.add_assoc p j,twiceA,Int.mul_assoc 2,Int.mul_left_comm (A (p+j)) 2,
      ← Int.mul_assoc 2 2,Int.mul_left_comm (B (A p))]
    omega

#print axioms stabilizes
end Cross
