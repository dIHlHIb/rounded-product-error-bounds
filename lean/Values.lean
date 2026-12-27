import Rule
namespace Cross
variable {a q x y : Int} {p : Nat}

instance (a q x : Int) : Decidable (eligible a q x) := by unfold eligible;infer_instance

theorem lastCheck (l : 1 ≤ q) (d : eligible a q x) (e : ¬ eligible a q (x+2)) :
    Last a q x := by
  refine ⟨d,?_⟩
  intro y v
  obtain ⟨_,_,_,_⟩ := d
  obtain ⟨_,_,_,_⟩ := v
  apply Int.le_of_not_gt
  intro bad
  apply e
  refine ⟨by omega,by omega,by omega,?_⟩
  have := Int.mul_le_mul (show x+2 ≤ y by omega) (show x+2-1-q ≤ y-1-q by omega)
    (by omega) (by omega)
  omega

def lengthBound (p : Nat) := if 22 ≤ p then 64 else (A p/8).toNat

def checked (p : Nat) (r y : Int) (xs : List Int) : Bool :=
  (List.range (lengthBound p)).all fun i =>
    let x := xs[i]?.getD 0
    let q := (i:Int)+1
    decide (eligible (A p) q x ∧ ¬eligible (A p) q (x+2) ∧
      value true p q x ≤ value true p r y ∧ value false p q x ≤ value false p r y)

theorem byTable (r y : Int) (xs : List Int) (d : Candidate p r y)
    (c : checked p r y xs = true) (s : Bool) : Wins s p r y := by
  refine ⟨d,?_⟩
  intro q x t
  have ⟨l,u,cutoff,e⟩ := t
  let i := (q-1).toNat
  have lt : i < lengthBound p := by unfold i lengthBound;split <;> omega
  have a := List.all_eq_true.mp c i (List.mem_range.mpr lt)
  dsimp only at a
  rw [show (i:Int)+1=q by unfold i;omega,decide_eq_true_eq] at a
  have f := lastCheck l a.1 a.2.1
  have eq := Int.le_antisymm (e.2 _ f.1) (f.2 _ e.1)
  rw [← eq]
  have h := a.2.2
  unfold value gain at h
  cases s <;> omega

def seven : List Int := [12,16,20,24,28,30,34,36,38,40,42,46,48,50,52,54]
def eight : List Int :=
  [16,24,28,34,38,42,46,48,52,56,58,62,64,66,70,72,74,78,80,82,84,86,88,90,94,96,98,100,102,104,106,106]

set_option maxRecDepth 8192 in
theorem atSeven (s : Bool) : Wins s 7 1 12 :=
  byTable 1 12 seven ⟨by decide,by decide,by decide,lastCheck (by decide) (by decide) (by decide)⟩
    (by decide) s

set_option maxRecDepth 8192 in
theorem atEight (s : Bool) : Wins s 8 2 24 :=
  byTable 2 24 eight ⟨by decide,by decide,by decide,lastCheck (by decide) (by decide) (by decide)⟩
    (by decide) s

theorem row7 : Supremum 7 10076160 ∧ SumMaximum 7 10076160 :=
  ⟨exactS (by decide) (atSeven false),exactM (by decide) (atSeven true)⟩

theorem row8 : Supremum 8 81592320 ∧ SumMaximum 8 81520896 :=
  ⟨exactS (by decide) (atEight false),exactM (by decide) (atEight true)⟩

example : Input true 7 0 (139*128) ∧ Input true 7 0 (235*128) ∧
    computed Binary.even 7 (139*128) (235*128) - (139*128)*(235*128) = 10076160 :=
  ⟨(wordEdge (p:=7) (h:=140) (by decide) (by decide) (by decide) (by decide)).1,
   (wordEdge (p:=7) (h:=236) (by decide) (by decide) (by decide) (by decide)).1, by decide⟩
#print axioms row7
#print axioms row8
end Cross
