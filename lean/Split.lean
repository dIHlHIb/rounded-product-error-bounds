import Output
namespace Cross
variable {a h k t x z g : Int}

theorem sumCap (ha : 128 ≤ a) (l : a ≤ h) (r : a ≤ k) (b : h*k ≤ B a) :
    h+k ≤ 3*a := by
  have w := Int.mul_nonneg (show 0 ≤ h-a by omega) (show 0 ≤ k-a by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a k] at w
  apply Int.le_of_mul_le_mul_right _ (show 0 < a by omega)
  rw [Int.add_mul,Int.mul_assoc 3]
  unfold B at b;rw [Int.mul_assoc 2] at b;omega

theorem tightSum (ha : 128 ≤ a) (l : a ≤ h) (r : a ≤ k)
    (u : h ≤ 2*a) (v : k ≤ 2*a) (b : (h-1)*(k-1) < B a) :
    h+k ≤ 3*a+2 := by
  by_cases e : h=a ∨ k=a
  · omega
  have := sumCap ha (h:=h-1) (k:=k-1) (by omega) (by omega) (Int.le_of_lt b)
  omega

theorem crossing (ha : 128 ≤ a) (d : Adj a h k)
    (b : (h-1)*(k-1) < B a) (o : Out a (h*k) z) : z = B a+4*a := by
  have := tightSum ha (by have := d.hl;omega) (by have := d.kl;omega) d.ht d.kt b
  rw [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at b
  exact o.jump d.above (by omega)

def Within (a t x z g : Int) : Prop :=
  if x < B a*t then z*t-x ≤ g ∧ x-z*t ≤ g
  else z*t-x ≤ 2*g ∧ x-z*t ≤ 2*g

theorem splitBound (ha : 128 ≤ a) (da : 2 ∣ a) (pt : 0 < t)
    (he : 2 ∣ h) (ke : 2 ∣ k) (lh : a ≤ h) (lk : a ≤ k)
    (uh : h ≤ 2*a) (uk : k ≤ 2*a)
    (lo : (h-1)*(k-1)*t ≤ x) (hi : x ≤ (h+1)*(k+1)*t)
    (o : Out a (h*k) z) (good : (4*a+2)*t ≤ g)
    (c : Adj a h k → (B a+4*a)*t-x ≤ g) :
    Within a t x z g := by
  have low : (h-1)*(k-1) = h*k-h-k+1 := by
    rw [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]; omega
  have high : (h+1)*(k+1) = h*k+h+k+1 := by
    rw [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]; omega
  have nn := Int.le_of_lt pt
  unfold Within
  split
  next b =>
    have e : (h-1)*(k-1) < B a :=
      Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt lo b) nn
    have w := tightSum ha lh lk uh uk e
    by_cases f : h*k ≤ B a
    · have := sumCap ha lh lk f
      have := o.low f
      have := Int.mul_le_mul_of_nonneg_right
        (show (h+1)*(k+1) ≤ z+(4*a+2) by omega) nn
      rw [Int.add_mul z] at this
      constructor
      · have w' := Int.mul_le_mul_of_nonneg_right
          (show z ≤ (h-1)*(k-1)+(4*a+2) by omega) nn
        rw [Int.add_mul] at w'; omega
      · omega
    by_cases f' : h*k ≤ B a+2*a
    · have := o.mid f'
      have := o.budget
      have u := Int.mul_le_mul_of_nonneg_right
        (show z ≤ (h-1)*(k-1)+(4*a+2) by omega) nn
      have v := Int.mul_le_mul_of_nonneg_right (show B a ≤ z+(4*a+2) by omega) nn
      rw [Int.add_mul] at u v
      omega
    have h0 : h ≠ a := by
      intro q; rw [q] at f
      have := Int.mul_le_mul_of_nonneg_left uk (show 0 ≤ a by omega)
      rw [Int.mul_left_comm,← Int.mul_assoc] at this; exact f this
    have k0 : k ≠ a := by
      intro q; rw [q] at f
      exact f (Int.mul_le_mul_of_nonneg_right uh (by omega))
    have d : Adj a h k := ⟨he,ke,by omega,by omega,uh,uk,by omega⟩
    rw [crossing ha d e o]
    have := c d
    have := Int.mul_le_mul_of_nonneg_right (show B a ≤ B a+4*a by omega) nn
    omega
  next b =>
    have := o.budget
    have u := Int.mul_le_mul_of_nonneg_right
        (show z ≤ (h-1)*(k-1)+2*(4*a+2) by omega) nn
    have v := Int.mul_le_mul_of_nonneg_right
        (show (h+1)*(k+1) ≤ z+2*(4*a+2) by omega) nn
    rw [Int.add_mul, Int.mul_assoc 2] at u
    rw [Int.add_mul z,Int.mul_assoc 2] at v
    omega

#print axioms splitBound
end Cross
