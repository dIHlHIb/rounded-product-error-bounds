import Binary
namespace Binary

variable {p k : Nat} {x y z : Int}

abbrev OnGrid (k : Nat) (x : Int) := (↑(2^k : Nat) : Int) ∣ x

theorem grid_weaken {j : Nat} (h : OnGrid k x) (le : j ≤ k) : OnGrid j x :=
  Int.dvd_trans (b:=(↑(2^k:Nat):Int)) (Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 le)) h

theorem rounded_grid (p : Nat) (x : Int) : OnGrid (shift p x) (rn p x) :=
  grid_dvd _ _ _

theorem word_grid (h : Word p x) : OnGrid (shift p x) x := by
  have t := rounded_grid p x
  rw [show rn p x = x from h] at t; exact t

theorem grid_preserved (p : Nat) (h : OnGrid k x) : OnGrid k (rn p x) := by
  rcases Nat.le_total k (shift p x) with s|s
  · exact grid_weaken (rounded_grid p x) s
  · have e : rn p x = x := grid_exact _ (Nat.pow_pos (by decide)) (grid_weaken h s)
    rw [e]; exact h

theorem fits (hp : 0 < p) (d : OnGrid k x) (b : x.natAbs ≤ 2^(p+k)) :
    Word p x := by
  rcases Nat.eq_or_lt_of_le b with e|l
  · exact rn_edge _ hp e
  · exact grid_exact _ (Nat.pow_pos (by decide)) (grid_weaken d (shift_lt hp l))

theorem ceiling (p : Nat) (x : Int) : x.natAbs < 2^(p+shift p x) := by
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  unfold shift; rw [lg_eq]; omega

end Binary
