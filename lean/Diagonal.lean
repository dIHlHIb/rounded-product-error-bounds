import Attain
namespace Cross
variable {s : Bool} {a h k q x y v w : Int}

theorem swap4 (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [Int.mul_assoc,Int.mul_left_comm b,← Int.mul_assoc]

theorem capDiagonal (ha : 128 ≤ a) (l : a ≤ v) (r : v ≤ w)
    (b : v*w < B a) : 4*(2*v+w) < 17*a := by
  have pa : 0 < a := by omega
  have pv : 0 < v := by omega
  have u := Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt pv)
  unfold B at b
  rw [Int.mul_assoc] at b
  have aa := Int.mul_pos pa pa
  have e : 12*v < 17*a := by
    apply Int.lt_of_not_ge
    intro f
    have := Int.mul_le_mul f f (by omega) (by omega)
    rw [swap4,swap4 12] at this
    omega
  have p := Int.mul_nonneg (show 0 ≤ 24*v-17*a by omega) (show 0 ≤ 17*a-12*v by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,swap4 24 v 17,
    swap4 24 v 12,swap4 17 a 17,swap4 17 a 12,
    Int.mul_comm a v] at p
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt pv)
  rw [Int.mul_assoc,Int.add_mul,Int.mul_assoc,Int.mul_comm w v,Int.mul_assoc 17,Int.mul_comm a v]
  omega

def eligible (a q x : Int) : Prop :=
  2 ∣ x ∧ q+1 ≤ x ∧ 3*x ≤ a+2+2*q ∧ x*(x-1-q) < q*a
def H (a x : Int) := a+x
def K (a q x : Int) := 2*a-2*(x-1-q)
def D (a q x : Int) := 2*(q*a-x*(x-1-q))
def W (a q x : Int) := D a q x + x - 2*(q+1)
def Last (a q x : Int) := eligible a q x ∧ ∀ y, eligible a q y → y ≤ x

theorem expand (a q x : Int) :
    H a x*K a q x = B a+2*a+D a q x := by
  unfold H K B D
  rw [Int.add_mul,Int.mul_sub a, Int.mul_sub x,Int.mul_left_comm a 2,
    Int.mul_left_comm a 2,Int.mul_left_comm x 2, Int.mul_left_comm x 2,
    Int.mul_assoc 2 a a,Int.mul_sub a,Int.mul_sub a, Int.mul_one,Int.mul_comm a x,
    Int.mul_comm a q, Int.mul_sub, Int.mul_sub,Int.mul_sub]
  omega

theorem corner (a q x : Int) :
    (H a x-1)*(K a q x-1) = B a-a+1+W a q x := by
  rw [Int.sub_mul,Int.mul_sub,expand,Int.mul_one,Int.one_mul]
  unfold H K W;omega

theorem eligibleAdj (ha : 128 ≤ a) (da : 2 ∣ a) (l : 1 ≤ q)
    (d : eligible a q x) : Adj a (H a x) (K a q x) := by
  have ⟨_,_,_,_⟩ := d
  constructor
  all_goals first | (rw [expand];unfold D;omega) | (unfold H;omega) | (unfold K;omega)

theorem improves (ha : 128 ≤ a) (da : 2 ∣ a) (l : 1 ≤ q) (s : Bool)
    (u : eligible a q x) (v : eligible a q y) (e : x < y) :
    cost s a (H a y) (K a q y) < cost s a (H a x) (K a q x) := by
  have r := (cornerEst ha (eligibleAdj ha da l v) s).2
  have t := (cornerEst ha (eligibleAdj ha da l u) s).1
  apply Int.lt_of_lt_of_le r
  apply Int.le_trans _ t
  apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg (by omega) (by omega))
  rw [corner,corner]
  have ⟨_,_,_,_⟩ := u
  have ⟨_,_,_,_⟩ := v
  have f := Int.mul_le_mul_of_nonneg_right (show 2 ≤ y-x by omega)
    (show 0 ≤ y+x-1-q by omega)
  rw [Int.sub_mul,Int.mul_sub y,Int.mul_sub y,Int.mul_add y,
      Int.mul_sub x,Int.mul_sub x,Int.mul_add x,Int.mul_comm y x,Int.mul_one,Int.mul_one] at f
  unfold W D
  rw [Int.mul_sub y,Int.mul_sub y,Int.mul_sub x,Int.mul_sub x,Int.mul_one,Int.mul_one]
  omega

theorem sortedBest (ha : 128 ≤ a) (da : 2 ∣ a) (s : Bool) :
    ∃ h k, Best s a h k ∧ h ≤ k := by
  obtain ⟨h,k,b⟩ := bestExists ha da s
  rcases Int.le_total h k with v|v
  · exact ⟨h,k,b,v⟩
  · have g := b.above
    rw [Int.mul_comm h k] at g
    refine ⟨k,h,⟨⟨b.ke,b.he,b.kl,b.hl,b.kt,b.ht,g⟩,?_⟩,v⟩
    intro i l u
    unfold cost;rw [Int.mul_comm];exact b.minimal i l u

theorem onDiagonal (ha : 128 ≤ a) (da' : 4 ∣ a) (d : Best s a h k) (o : h ≤ k) :
    ∃ q x, h = H a x ∧ k = K a q x ∧ 1 ≤ q ∧ 8*q ≤ a ∧ Last a q x := by
  have da : 2 ∣ a := by omega
  have ⟨_,_,_,_,_,_,_⟩ := d.toAdj
  have lo := (cornerEst ha d.toAdj s).1
  have b := beats ha da d
  have r := Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt lo b)
    (Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a by omega))
  have t := capDiagonal ha (v:=h-1) (w:=k-1) (by omega) (by omega) (by omega)
  let x := h-a
  let q := h+k/2-2*a-1
  have e : h = H a x := by unfold H x;omega
  have f : k = K a q x := by unfold K q x;omega
  have z := d.above
  rw [e,f,expand] at z
  unfold D at z
  have xx : 2 ≤ x := by unfold x;omega
  have y : 0 ≤ x-1-q := by unfold x q;omega
  have := Int.mul_nonneg (show 0 ≤ x by omega) y
  have pq : 1 ≤ q := by
    have : 0*a < q*a := by rw [Int.zero_mul];omega
    exact Int.lt_of_mul_lt_mul_right this (by omega)
  have v : eligible a q x := by
    unfold K at f; unfold H at e
    exact ⟨by omega,by omega,by omega,by omega⟩
  have t' : 8*q < a+4 := by unfold q;omega
  have cap : 8*q ≤ a := by omega
  refine ⟨q,x,e,f,pq,cap,v,?_⟩
  intro j w
  have ub := d.minimal _ _ (eligibleAdj ha da pq w)
  rw [e,f] at ub
  apply Int.le_of_not_gt
  intro bad
  have := improves ha da pq s v w bad
  omega

#print axioms onDiagonal
end Cross
