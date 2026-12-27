import SumGap
namespace Cross

def B (a : Int) := 2*a*a
def flag (s : Bool) (h : Int) := if s then h%4/2 else 0
def edge (s : Bool) (a h : Int) := (h-1)*a + flag s h
def cost (s : Bool) (a h k : Int) := edge s a h * edge s a k
def gain (s : Bool) (a h k : Int) := (B a + 4*a)*(a*a) - cost s a h k

structure Adj (a h k : Int) : Prop where
  he : 2 ∣ h
  ke : 2 ∣ k
  hl : a+2 ≤ h
  kl : a+2 ≤ k
  ht : h ≤ 2*a
  kt : k ≤ 2*a
  above : B a+2*a < h*k

structure Best (s : Bool) (a h k : Int) : Prop extends Adj a h k where
  minimal : ∀ i l, Adj a i l → cost s a h k ≤ cost s a i l

variable {s : Bool} {a h k i l : Int}
theorem offset (s : Bool) (h : Int) : 0 ≤ flag s h ∧ flag s h ≤ 1 := by
  unfold flag; split <;> omega

theorem cornerEst (ha : 128 ≤ a) (d : Adj a h k) (s : Bool) :
    (h-1)*(k-1)*(a*a) ≤ cost s a h k ∧
    cost s a h k < ((h-1)*(k-1)+4)*(a*a) := by
  have ⟨_,_,_,_,_,_,_⟩ := d
  have u := offset s h
  have v := offset s k
  have pa : 0 < a := by omega
  have lh := Int.mul_pos (show 0 < h-1 by omega) pa
  have lk := Int.mul_pos (show 0 < k-1 by omega) pa
  have e : (h-1)*a*((k-1)*a) = (h-1)*(k-1)*(a*a) := by
    rw [Int.mul_assoc, Int.mul_left_comm a, ← Int.mul_assoc]
  have t := Int.mul_le_mul_of_nonneg_right d.ht (Int.le_of_lt pa)
  have w := Int.mul_le_mul_of_nonneg_right d.kt (Int.le_of_lt pa)
  rw [Int.mul_assoc 2] at t w
  unfold cost edge
  constructor
  · rw [← e]
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  · apply Int.lt_of_le_of_lt (Int.mul_le_mul
      (show (h-1)*a + flag s h ≤ (h-1)*a+1 by omega)
      (show (k-1)*a + flag s k ≤ (k-1)*a+1 by omega) (by omega) (by omega))
    rw [Int.add_mul,Int.one_mul,Int.mul_add, e, Int.mul_one, Int.add_mul]
    have yy : (h-1)*a = h*a-a := by rw [Int.sub_mul,Int.one_mul]
    have zz : (k-1)*a = k*a-a := by rw [Int.sub_mul,Int.one_mul]
    omega

theorem bestExists (ha : 128 ≤ a) (da : 2 ∣ a) (s : Bool) :
    ∃ h k, Best s a h k := by
  obtain ⟨h,k,r,c⟩ := families ha da
  have base : Adj a h k :=
    ⟨c.evenH,c.evenK,c.hLo,c.kLo,Int.le_of_lt c.hHi,Int.le_of_lt c.kHi,c.cross⟩
  have find : ∀ n : Nat, ∃ u v, Adj a u v ∧
      ∀ i l, Adj a i l → cost s a i l ≤ n → cost s a u v ≤ cost s a i l := by
    intro n
    induction n with
    | zero =>
      refine ⟨h,k,base,?_⟩
      intro i l d b
      have := (cornerEst ha d s).1
      have := Int.mul_pos (Int.mul_pos (show 0 < i-1 from by have := d.hl; omega)
        (show 0 < l-1 from by have := d.kl; omega))
        (Int.mul_pos (show 0 < a by omega) (show 0 < a by omega))
      omega
    | succ n ih =>
      obtain ⟨u,v,d,w⟩ := ih
      by_cases b : ∃ i l, Adj a i l ∧ cost s a i l ≤ (n:Int)
      · obtain ⟨i,l,e,f⟩ := b
        have := w i l e f
        refine ⟨u,v,d,?_⟩
        intro j t g y
        by_cases z : cost s a j t ≤ (n:Int)
        · exact w j t g z
        · omega
      · by_cases e : ∃ i l, Adj a i l ∧ cost s a i l = (n:Int)+1
        · obtain ⟨i,l,f,g⟩ := e
          refine ⟨i,l,f,?_⟩
          intro j t x _
          have : ¬cost s a j t ≤ n := fun y => b ⟨j,t,x,y⟩
          omega
        · refine ⟨h,k,base,?_⟩
          intro j t x y
          have : ¬cost s a j t ≤ n := fun z => b ⟨j,t,x,z⟩
          exact False.elim (e ⟨j,t,x,by omega⟩)
  obtain ⟨i,l,d,w⟩ := find (cost s a h k).toNat
  have := w h k base (by omega)
  refine ⟨i,l,d,?_⟩
  intro u v g
  by_cases e : cost s a u v ≤ (cost s a h k).toNat
  · exact w u v g e
  · omega

theorem beats (ha : 128 ≤ a) (da : 2 ∣ a) (d : Best s a h k) :
    cost s a h k < (B a - 2)*(a*a) := by
  obtain ⟨i,l,r,c⟩ := families ha da
  have e : Adj a i l :=
    ⟨c.evenH,c.evenK,c.hLo,c.kLo,Int.le_of_lt c.hHi,Int.le_of_lt c.kHi,c.cross⟩
  apply Int.lt_of_le_of_lt (d.minimal i l e)
  apply Int.lt_of_lt_of_le (cornerEst ha e s).2
  apply Int.mul_le_mul_of_nonneg_right
  · unfold B; have := c.gap; have := c.small; omega
  · exact Int.mul_nonneg (by omega) (by omega)

#print axioms bestExists
#print axioms beats
end Cross
