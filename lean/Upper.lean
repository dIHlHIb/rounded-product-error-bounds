import Split
namespace Cross
open Binary
variable {s : Bool} {p j : Nat} {h k m n i l t a : Int}

def SumOf (p : Nat) (m : Int) := ∃ a b, Word p a ∧ Word p b ∧ a+b=m

def Input (s : Bool) (p j : Nat) (m : Int) : Prop :=
  A p*A (p+j) ≤ m ∧ m < 2*(A p*A (p+j)) ∧ (s = true → SumOf p m)

theorem edgeLo (hp : 7 ≤ p) (d : Input s p j m)
    (r : Near (A (p+j)) m h) (l : A p+2 ≤ h) :
    edge s (A p) h*A j ≤ m := by
  have b := r.lo
  unfold edge
  rw [Int.add_mul,Int.mul_assoc,← aadd]
  by_cases e : flag s h = 0
  · rw [e,Int.zero_mul];omega
  have f : s=true := by unfold flag at e; cases s <;> simp_all only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
  have g : h % 4 ≠ 0 := by intro y;unfold flag at e;rw [y] at e;simp at e
  have l' : (h-1)*A (p+j) < m := by
    have : m ≠ (h-1)*A (p+j) := fun u => g (Int.emod_eq_zero_of_dvd (r.tie (.inl u)))
    omega
  obtain ⟨a,b,w,v,eq⟩ := d.2.2 f
  rw [← eq] at l' ⊢
  have q := r.evenH
  have := gapSum hp w v (x:=h-1) (by omega) (by omega) l'
  have := offset s h
  rw [show flag s h=1 by omega,Int.one_mul];omega

theorem regroup (x y b : Int) : x*b*(y*b) = x*y*(b*b) := by
  rw [Int.mul_assoc,Int.mul_left_comm b,← Int.mul_assoc]

theorem outputBounds (hp : 7 ≤ p)
    (l : A p ≤ h) (r : A p ≤ k) (u : h ≤ 2*A p) (v : k ≤ 2*A p) :
    Out (A p) (h*k) (rn p (h*k)) := by
  have := apos p
  apply out hp
  · exact Int.mul_le_mul l r (by omega) (by omega)
  · have q := Int.mul_le_mul u v (by omega) (by omega)
    rw [Int.mul_assoc 2,Int.mul_left_comm (A p) 2, ← Int.mul_assoc 2 2] at q
    exact q

theorem scaleOut (hp : 7 ≤ p) (e : rn p m = h*A j) (f : rn p n = k*A j) :
    computed even p m n = rn p (h*k)*(A j*A j) := by
  change rn p (rn p m * rn p n) = _
  rw [e,f,regroup,← aadd,apow,rn_scale (by omega)]

def Bound (a T X Y G : Int) : Prop :=
  if X < B a*T then Y-X ≤ G ∧ X-Y ≤ G
  else Y-X ≤ 2*G ∧ X-Y ≤ 2*G

def Holds (p j : Nat) (m n g : Int) : Prop :=
  Bound (A p) (A (p+j)*A (p+j)) (m*n) (computed even p m n) (g*(A j*A j))

theorem upper (hp : 7 ≤ p) (b : Best s (A p) i l)
    (dm : Input s p j m) (dn : Input s p j n) :
    Holds p j m n (gain s (A p) i l) := by
  have ha := size hp
  have pa := apos p
  have pj := apos j
  have pt := apos (p+j)
  have da : 2 ∣ A p := by have := four hp;omega
  obtain ⟨h,e,r⟩ := normalized dm.1 dm.2.1
  obtain ⟨k,f,v⟩ := normalized dn.1 dn.2.1
  have ⟨hu,hw⟩ := between hp dm.1 dm.2.1 r
  have ⟨ku,kw⟩ := between hp dn.1 dn.2.1 v
  have o := outputBounds hp hu ku hw kw
  have y := scaleOut hp e f
  have pos := Int.mul_pos pa pt
  have pm := dm.1
  have pn := dn.1
  have ek : A (p+j)*A (p+j) = A p*A p*(A j*A j) := by rw [aadd,regroup]
  unfold Holds
  rw [y]
  apply splitBound ha da (Int.mul_pos pt pt) r.evenH v.evenH hu ku hw kw _ _ o
  · rw [ek,← Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt (Int.mul_pos pj pj))
    have := beats ha da b
    unfold gain
    rw [Int.sub_mul] at this
    rw [Int.add_mul,Int.add_mul]
    omega
  · intro d
    have lo := edgeLo hp dm r d.hl
    have hi := edgeLo hp dn v d.kl
    have z : 0 ≤ edge s (A p) k := by
      have := offset s k;have := Int.mul_pos (show 0 < k-1 by omega) pa;unfold edge;omega
    have u := Int.mul_le_mul lo hi (Int.mul_nonneg z (by omega)) (by omega)
    rw [regroup] at u
    have lower := Int.mul_le_mul_of_nonneg_right (b.minimal h k d)
      (Int.le_of_lt (Int.mul_pos pj pj))
    unfold gain cost at *
    rw [ek,← Int.mul_assoc,Int.sub_mul]
    omega
  · rw [← regroup]
    exact Int.mul_le_mul r.lo v.lo (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · rw [← regroup]
    exact Int.mul_le_mul r.hi v.hi (by omega) (Int.mul_nonneg (by omega) (by omega))

#print axioms upper
end Cross
