import Upper
namespace Cross
open Binary
variable {p j : Nat} {s : Bool} {h k a x m n : Int}

theorem nearEdge (hp : 7 ≤ p) (he : 2 ∣ h) (hl : A p+2 ≤ h) (hu : h ≤ 2*A p)
    (u : 0 ≤ x) (v : x ≤ 1) (tie : x=0 → 4 ∣ h) :
    let m := (h-1)*A (p+j)+x
    A p*A (p+j) ≤ m ∧ m < 2*(A p*A (p+j)) ∧ rn p m = h*A (p+j) := by
  have pj := apos j
  have pt : 1 < A (p+j) := by
    rw [aadd]
    have := Int.mul_le_mul_of_nonneg_right (size hp) (Int.le_of_lt pj)
    omega
  have l := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt (apos (p+j)))
  have r := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt (apos (p+j)))
  rw [Int.add_mul] at l
  rw [Int.mul_assoc] at r
  dsimp only
  rw [Int.sub_mul,Int.one_mul]
  refine ⟨by omega,by omega,rounds (by omega) (by omega) ?_⟩
  constructor
  · exact he
  · rw [Int.sub_mul,Int.one_mul];omega
  · rw [Int.add_mul,Int.one_mul];omega
  · rw [Int.sub_mul,Int.one_mul,Int.add_mul,Int.one_mul]
    intro e;exact tie (by omega)

theorem wordEdge (hp : 7 ≤ p) (he : 2 ∣ h) (hl : A p+2 ≤ h) (hu : h ≤ 2*A p) :
    Input true p 0 (edge true (A p) h) ∧ rn p (edge true (A p) h) = h*A p := by
  have ha := size hp
  have pa := apos p
  have ⟨u,v⟩ := offset true h
  have t := nearEdge (j:=0) hp he hl hu u v (by unfold flag;simp;omega)
  have w : Word p h := by
    apply fits (k:=1) (by omega) he
    rw [Nat.pow_succ];unfold A at *;omega
  have z : Word p (h*A p) := by
    unfold Word;rw [apow,rn_scale (by omega),show rn p h=h from w]
  have r : Word p (-A p+flag true h) := by
    apply fits (k:=0) (by omega) (Int.one_dvd _)
    rw [Nat.add_zero];unfold A at *;omega
  refine ⟨⟨t.1,t.2.1,fun _ => ⟨_,_,z,r,?_⟩⟩,t.2.2⟩
  unfold edge;rw [Int.sub_mul,Int.one_mul];omega

theorem bestRounds (hp : 7 ≤ p) (b : Best s (A p) h k) :
    rn p (h*k) = B (A p)+4*A p := by
  have ha := size hp
  have pa := apos p
  have g := beats ha (by have := four hp;omega) b
  have e := (cornerEst ha b.toAdj s).1
  have t := Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt e g) (Int.le_of_lt (Int.mul_pos pa pa))
  exact crossing ha b.toAdj (by omega)
    (outputBounds hp (by have := b.hl;omega) (by have := b.kl;omega) b.ht b.kt)

theorem attained (hp : 7 ≤ p) (b : Best true (A p) h k) :
    ∃ m n, Input true p 0 m ∧ Input true p 0 n ∧
      m*n < B (A p)*(A p*A p) ∧ computed even p m n - m*n = gain true (A p) h k := by
  have ⟨d,e⟩ := wordEdge hp b.he b.hl b.ht
  have ⟨u,v⟩ := wordEdge hp b.ke b.kl b.kt
  refine ⟨_,_,d,u,?_,?_⟩
  · have g := beats (size hp) (by have := four hp;omega) b
    have := Int.mul_pos (apos p) (apos p)
    rw [Int.sub_mul] at g;unfold cost at g;omega
  · rw [scaleOut hp e v,bestRounds hp b];rfl

theorem approach (hp : 7 ≤ p) (b : Best false (A p) h k) (j : Nat) (jj : 1 ≤ j) :
    ∃ m n, Input false p j m ∧ Input false p j n ∧
      m*n < B (A p)*(A (p+j)*A (p+j)) ∧
      gain false (A p) h k*(A j*A j) <
        computed even p m n - m*n + 4*A p*A (p+j) := by
  have ⟨e,f,g⟩ := nearEdge (j:=j) hp b.he b.hl b.ht (x:=1) (by decide) (by decide) (by omega)
  have ⟨u,v,w⟩ := nearEdge (j:=j) hp b.ke b.kl b.kt (x:=1) (by decide) (by decide) (by omega)
  refine ⟨_,_,⟨e,f,by simp⟩,⟨u,v,by simp⟩,?_⟩
  have pt := apos (p+j)
  have jpos := apos j
  have ha := size hp
  have h1 := Int.mul_le_mul_of_nonneg_right b.ht (Int.le_of_lt pt)
  have k1 := Int.mul_le_mul_of_nonneg_right b.kt (Int.le_of_lt pt)
  rw [Int.mul_assoc] at h1 k1
  have c : cost false (A p) h k = (h-1)*(k-1)*(A p*A p) := by
    simp only [cost,edge,flag,Bool.false_eq_true,↓reduceIte,Int.add_zero]
    exact regroup _ _ _
  have g' := beats ha (by have := four hp;omega) b
  have q := Int.le_of_mul_le_mul_right (Int.le_trans (cornerEst ha b.toAdj false).1
    (Int.le_of_lt g')) (Int.mul_pos (apos p) (apos p))
  have q' := Int.mul_le_mul_of_nonneg_right q (Int.le_of_lt (Int.mul_pos pt pt))
  rw [Int.sub_mul (B (A p))] at q'
  have hh := Int.mul_le_mul_of_nonneg_right
    (show (h-1)+(k-1) ≤ 3*A p from by
      have := tightSum ha (h:=h) (k:=k) (by have:=b.hl;omega) (by have:=b.kl;omega)
        b.ht b.kt (by omega);omega) (Int.le_of_lt pt)
  rw [Int.add_mul,Int.mul_assoc] at hh
  have rem : 2*(A p*A (p+j)) ≤ A (p+j)*A (p+j) := by
    have z : 2 ≤ A j := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) jj)
    rw [← Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt pt)
    rw [aadd,Int.mul_comm 2];exact Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt (apos p))
  have ew : A p*A p*(A j*A j) = A (p+j)*A (p+j) := by rw [aadd,regroup]
  rw [scaleOut hp g w,bestRounds hp b]
  unfold gain
  rw [c,Int.sub_mul _ _ (A j*A j), Int.mul_assoc _ (A p*A p),ew,
    Int.mul_assoc _ (A p*A p),ew, Int.add_mul _ 1,Int.one_mul,Int.mul_add _ _ 1,
    Int.mul_one, regroup,Int.mul_assoc 4]
  have := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt pt)
  omega

#print axioms wordEdge
#print axioms attained
#print axioms approach
end Cross
