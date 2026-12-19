import Operational

namespace Xinghan.History
open Filter Finset
open scoped Topology

/-- A history is generated from one initial direction and a list of switches.
Only the switches survive observation. -/
def states (s : Bool) : List Bool → List Bool
  | [] => [s]
  | t :: ts => s :: states (s ^^ t) ts

def parity : List Bool → Bool
  | [] => false
  | s :: xs => s ^^ parity xs

theorem states_length (s : Bool) (ts : List Bool) :
    (states s ts).length = ts.length+1 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => simp [states,ih]

theorem flipped (ts : List Bool) (s : Bool) :
    parity (states (!s) ts) =
      if ts.length % 2 = 0 then !(parity (states s ts)) else parity (states s ts) := by
  induction ts generalizing s with
  | nil => cases s <;> rfl
  | cons t ts ih =>
    simp only [states,parity,List.length_cons]
    rw [show (!s ^^ t) = !(s ^^ t) by cases s <;> cases t <;> rfl, ih (s ^^ t)]
    by_cases h : ts.length % 2 = 0
    · rw [ite_eq_left h,ite_eq_right (show ¬ (ts.length+1)%2=0 by omega)]
      cases parity (states (s ^^ t) ts) <;> cases s <;> rfl
    · rw [ite_eq_right h,ite_eq_left (show (ts.length+1)%2=0 by omega)]
      cases parity (states (s ^^ t) ts) <;> cases s <;> rfl

theorem recover (ts : List Bool) :
    (∃ y : Bool, ∀ s, parity (states s ts) = y) ↔ (ts.length+1)%2 = 0 := by
  constructor
  · rintro ⟨y,h⟩
    by_contra he
    have e := flipped ts false
    rw [ite_eq_left (show ts.length%2=0 by omega),h,h] at e
    cases y <;> contradiction
  · intro h
    refine ⟨parity (states false ts),fun s => ?_⟩
    cases s with
    | false => rfl
    | true => exact (flipped ts false).trans (ite_eq_right (show ¬ts.length%2=0 by omega))

theorem cost (k : ℕ) :
    Operational.bits (Fintype.card (Fin k → Bool)) = k ∧
    Operational.bits (Fintype.card (Bool × (Fin k → Bool))) = k+1 := by
  simp only [Operational.bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_prod,← pow_succ',Nat.clog_pow _ _ (by decide : 1 < 2), and_self]

noncomputable def charge (r : ℕ → ℕ) (k : ℕ) := Real.log (r k) / k

/-- Missing joint states need only have subexponential multiplicative cost.
Full rectangularity at every finite length is unnecessary. -/
theorem additive_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (r : ℕ → ℕ) (hr : ∀ k, 0 < r k) :
    Tendsto (charge r) atTop (𝓝 (Real.log m + Real.log n)) ↔
    Tendsto (fun k : ℕ => Real.log (((m:ℝ)*n)^k / (r k:ℝ)) / k) atTop (𝓝 0) := by
  let L := Real.log m + Real.log n
  have h : (fun k : ℕ => Real.log (((m:ℝ)*n)^k / (r k:ℝ)) / k) =ᶠ[atTop]
      (fun k => L - charge r k) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have h₀ : (0:ℝ) < r k := by exact_mod_cast hr k
    unfold L charge
    rw [Real.log_div (by positivity) h₀.ne',Real.log_pow,
      Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    field_simp
  rw [tendsto_congr' h]
  constructor
  · intro f
    simpa [L] using (tendsto_const_nhds (x:=L)).sub f
  · intro f
    simpa [L] using (tendsto_const_nhds (x:=L)).sub f

end Xinghan.History
