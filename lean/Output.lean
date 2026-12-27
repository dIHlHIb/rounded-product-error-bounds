import Rounding
namespace Cross
open Binary
variable {p : Nat} {a h k x z : Int}

structure Out (a x z : Int) : Prop where
  budget : x-2*a ≤ z ∧ z ≤ x+2*a
  low : x ≤ B a → x-a ≤ z ∧ z ≤ x+a
  mid : x ≤ B a+2*a → z ≤ B a
  jump : B a+2*a < x → x < B a+6*a → z = B a+4*a

theorem out (hp : 7 ≤ p) (l : A p*A p ≤ x) (u : x ≤ 4*(A p*A p)) :
    Out (A p) x (rn p x) := by
  have ha := size hp
  have pa := apos p
  have big := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt pa)
  have eb : B (A p) = 2*(A p*A p) := Int.mul_assoc _ _ _
  rcases Int.lt_trichotomy x (B (A p)) with f|f|f
  · obtain ⟨q,e,d⟩ := normalized l (by omega)
    rw [e]
    have t := d.lo; have v := d.hi
    rw [Int.sub_mul,Int.one_mul] at t
    rw [Int.add_mul,Int.one_mul] at v
    have m := Int.le_of_mul_le_mul_right
      (Int.le_trans d.lo (Int.le_of_lt (show x < 2*A p*A p from f))) pa
    have := d.evenH
    have := Int.mul_le_mul_of_nonneg_right (show q ≤ 2*A p by omega) (Int.le_of_lt pa)
    change q*A p ≤ B (A p) at this
    constructor <;> intros <;> omega
  · have e : rn p x = x := by
      apply rn_edge even (k:=p+1) (by omega)
      have eq : A (p+(p+1)) = B (A p) := by
        rw [aadd p, aadd p 1, show A 1=2 by decide,← Int.mul_assoc,eb];omega
      rw [f,← eq];rfl
    rw [e]
    constructor <;> intros <;> omega
  · by_cases top : x = 4*(A p*A p)
    · have e : rn p x = x := by
        apply rn_edge even (k:=p+1+1) (by omega)
        have eq : A (p+(p+1+1)) = 4*(A p*A p) := by
          rw [aadd p, aadd (p+1) 1, aadd p 1, show A 1=2 by decide,
              ← Int.mul_assoc,← Int.mul_assoc]; omega
        rw [top,← eq];rfl
      rw [e]
      constructor <;> intros <;> omega
    have eq : A (p+1) = 2*A p := by rw [aadd,show A 1=2 by decide]; omega
    have b : A p*A (p+1) = B (A p) := by rw [eq,Int.mul_left_comm,eb]
    obtain ⟨q,e,d⟩ := normalized (show A p*A (p+1) ≤ x by omega) (by omega)
    rw [e]
    rw [eq] at d ⊢
    have t := d.lo; have v := d.hi
    have qb : A p*(2*A p) = B (A p) := by rw [Int.mul_left_comm,eb]
    rw [Int.sub_mul,Int.one_mul] at t
    rw [Int.add_mul,Int.one_mul] at v
    constructor
    · omega
    · omega
    · intro sm
      by_cases w : x = B (A p)+2*A p
      · have n : Near (2*A p) x (A p) := by
          refine ⟨by have := four hp; omega,?_,?_,fun _ => four hp⟩
          · rw [Int.sub_mul,Int.one_mul];omega
          · rw [Int.add_mul,Int.one_mul];omega
        rw [nearUnique (by omega) d n,qb]; omega
      · have := Int.lt_of_mul_lt_mul_right
          (show (q-2)*(2*A p) < A p*(2*A p) by rw [Int.sub_mul,← Int.mul_assoc 2 2];omega)
          (show 0 ≤ 2*A p by omega)
        have := d.evenH; have := four hp
        have le : q ≤ A p := by omega
        rw [← qb];exact Int.mul_le_mul_of_nonneg_right le (by omega)
    · intro lb ub
      have n : Near (2*A p) x (A p+2) := by
        have := four hp
        have s : (A p+2-1)*(2*A p) = B (A p)+2*A p := by
          rw [show A p+2-1=A p+1 by omega,Int.add_mul,Int.one_mul,qb]
        have t' : (A p+2+1)*(2*A p) = B (A p)+6*A p := by
          rw [Int.add_mul,Int.add_mul,Int.one_mul,qb,← Int.mul_assoc 2 2]; omega
        constructor <;> omega
      rw [nearUnique (by omega) d n,Int.add_mul,qb,← Int.mul_assoc 2 2];omega

#print axioms out
end Cross
