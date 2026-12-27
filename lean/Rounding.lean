import Corners
namespace Cross
open Binary
variable {p j : Nat} {x y a h k t : Int}

structure Near (t x h : Int) : Prop where
  evenH : 2 ∣ h
  lo : (h-1)*t ≤ x
  hi : x ≤ (h+1)*t
  tie : (x = (h-1)*t ∨ x = (h+1)*t) → 4 ∣ h

theorem nearUnique (pt : 0 < t) (u : Near t x h) (v : Near t x k) : h = k := by
  have le : ∀ i l, Near t x i → Near t x l → i ≤ l := by
    intro i l c d
    have m := Int.le_of_mul_le_mul_right (Int.le_trans c.lo d.hi) pt
    have := c.evenH; have := d.evenH
    by_cases e : i ≤ l
    · exact e
    have f : i-1=l+1 := by omega
    have u := c.lo; rw [f] at u
    have g := d.hi
    have := d.tie (.inr (by omega))
    have := c.tie (.inl (by rw [f];omega))
    omega
  exact Int.le_antisymm (le _ _ u v) (le _ _ v u)

theorem nearestGrid (pt : 0 < t) (x : Int) :
    ∃ h, grid even (2*t).toNat x = h*t ∧ Near t x h := by
  let d := (2*t).toNat
  let q := x/(d:Int)
  let r := x%(d:Int)
  have de : (d:Int) = 2*t := by unfold d; omega
  have g : r+(d:Int)*q = x ∧ 0 ≤ r ∧ r < (d:Int) :=
    (Int.ediv_emod_unique (by omega)).mp ⟨rfl,rfl⟩
  rw [de,Int.mul_right_comm] at g
  change ∃ h, (if 2*r > (d:Int) ∨ (2*r = (d:Int) ∧ even x q) then
    (d:Int)*(q+1) else (d:Int)*q) = h*t ∧ Near t x h
  rw [de]
  unfold even
  simp only [beq_iff_eq]
  split
  · refine ⟨2*(q+1), by rw [Int.mul_right_comm], ⟨by omega,?_,?_,?_⟩⟩
    all_goals simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_one,Int.one_mul,
      Int.mul_assoc] at *; omega
  · refine ⟨2*q, by rw [Int.mul_right_comm], ⟨by omega,?_,?_,?_⟩⟩
    all_goals simp only [Int.add_mul,Int.sub_mul,Int.one_mul,Int.mul_assoc] at *; omega

theorem normalized {x : Int} (l : A p*A j ≤ x) (u : x < 2*(A p*A j)) :
    ∃ h, rn p x = h*A j ∧ Near (A j) x h := by
  have e := Int.mul_pos (apos p) (apos j)
  rw [← aadd] at l u e
  have f := shift_binade (p:=p) (k:=j) (x:=x) (by unfold A at *;omega)
    (by rw [Nat.pow_succ];unfold A at *;omega)
  have g : 2^(j+1)=(2*A j).toNat := by rw [Nat.pow_succ]; unfold A; omega
  unfold rn rnWith
  rw [f,g]
  exact nearestGrid (apos _) x

theorem rounds (l : A p*A j ≤ x) (u : x < 2*(A p*A j)) (n : Near (A j) x h) :
    rn p x = h*A j := by
  obtain ⟨i,e,d⟩ := normalized l u
  rw [e, nearUnique (apos _) d n]

theorem between (hp : 7 ≤ p) (l : A p*A j ≤ x) (u : x < 2*(A p*A j))
    (n : Near (A j) x h) : A p ≤ h ∧ h ≤ 2*A p := by
  have := Int.le_of_mul_le_mul_right (Int.le_trans l n.hi) (apos _)
  rw [← Int.mul_assoc] at u
  have := Int.le_of_mul_le_mul_right (Int.le_trans n.lo (Int.le_of_lt u)) (apos _)
  have := four hp; have := n.evenH
  omega

#print axioms rounds
end Cross
