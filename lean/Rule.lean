import RealBounds
import Gap
namespace Cross
open Binary
variable {p : Nat} {a q x y h k g : Int} {s : Bool}

def Candidate (p : Nat) (q x : Int) : Prop :=
  1 ≤ q ∧ 8*q ≤ A p ∧ (22 ≤ p → q ≤ 64) ∧ Last (A p) q x

def Wins (s : Bool) (p : Nat) (q x : Int) : Prop :=
  Candidate p q x ∧ ∀ r y, Candidate p r y →
    cost s (A p) (H (A p) x) (K (A p) q x) ≤ cost s (A p) (H (A p) y) (K (A p) r y)

def value (s : Bool) (p : Nat) (q x : Int) :=
  gain s (A p) (H (A p) x) (K (A p) q x)

theorem candidateAdj (hp : 7 ≤ p) (d : Candidate p q x) :
    Adj (A p) (H (A p) x) (K (A p) q x) :=
  eligibleAdj (size hp) (by have := four hp;omega) d.1 d.2.2.2.1

theorem found (hp : 7 ≤ p) (s : Bool) :
    ∃ q x, Candidate p q x ∧ Best s (A p) (H (A p) x) (K (A p) q x) := by
  have ha := size hp
  have da : 2 ∣ A p := by have := four hp;omega
  obtain ⟨h,k,b,o⟩ := sortedBest ha da s
  obtain ⟨q,x,e,f,l,u,t⟩ := onDiagonal ha (four hp) b o
  rw [e,f] at b
  refine ⟨q,x,⟨l,u,?_,t⟩,b⟩
  intro big
  have m : 4194304 ≤ A p := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) big)
  exact shortList m da u t.1 b

theorem winner (hp : 7 ≤ p) (s : Bool) : ∃ q x, Wins s p q x := by
  obtain ⟨q,x,c,b⟩ := found hp s
  exact ⟨q,x,c,fun _ _ d => b.minimal _ _ (candidateAdj hp d)⟩

theorem optimal (hp : 7 ≤ p) (d : Wins s p q x) :
    Best s (A p) (H (A p) x) (K (A p) q x) := by
  obtain ⟨r,y,c,b⟩ := found hp s
  exact ⟨candidateAdj hp d.1,fun i l e => Int.le_trans (d.2 r y c) (b.minimal i l e)⟩

def SumMaximum (p : Nat) (g : Int) : Prop :=
  (∀ j m n, Input true p j m → Input true p j n → Holds p j m n g) ∧
  ∃ m n, Input true p 0 m ∧ Input true p 0 n ∧ m*n < B (A p)*(A p*A p) ∧
    computed even p m n-m*n = g

def Supremum (p : Nat) (g : Int) : Prop :=
  (∀ start, ∀ m n : Factor p start, ∃ h k, Stable m h ∧ Stable n k ∧ RealBound m n (rn p (h*k)) g) ∧
  (∀ q d : Int, 0 < d → q < d*g → ∃ start, ∃ m n : Factor p start, Above m n q d)

theorem exactM (hp : 7 ≤ p) (d : Wins true p q x) :
    SumMaximum p (value true p q x) :=
  ⟨fun _ _ _ => upper hp (optimal hp d), attained hp (optimal hp d)⟩

theorem exactS (hp : 7 ≤ p) (d : Wins false p q x) :
    Supremum p (value false p q x) :=
  ⟨fun _ => realUpper hp (optimal hp d),realLower hp (optimal hp d)⟩

theorem exactMaxima (hp : 7 ≤ p) :
    (∃ q x, Wins false p q x ∧ Supremum p (value false p q x)) ∧
    (∃ q x, Wins true p q x ∧ SumMaximum p (value true p q x)) := by
  obtain ⟨r,y,u⟩ := winner hp false
  obtain ⟨q,x,v⟩ := winner hp true
  exact ⟨⟨r,y,u,exactS hp u⟩,⟨q,x,v,exactM hp v⟩⟩

theorem formula (hp : 7 ≤ p) (d : Wins false p q x) :
    value false p q x = (5*A p-1-W (A p) q x)*(A p*A p) ∧
    0 < W (A p) q x+3 ∧ A p < (W (A p) q x+3)*(W (A p) q x+3) := by
  have ⟨l,u,_,t⟩ := d.1
  have ha := size hp
  refine ⟨?_,gap ha l u t.1⟩
  unfold value gain
  simp only [cost,edge,flag,Bool.false_eq_true,↓reduceIte,Int.add_zero]
  rw [regroup,corner,← Int.sub_mul];congr 1;omega

#print axioms optimal
#print axioms exactM
#print axioms exactS
#print axioms exactMaxima
#print axioms formula
end Cross
