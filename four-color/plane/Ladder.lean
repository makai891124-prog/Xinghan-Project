import OrderChain

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R D : Type} [Fintype R]


/-- A record in increasing row order. The list of controls is stored
    backwards, in the order in which the algorithm will pay the rows. -/
inductive Ladder (A : R → I → Digit) (order : R → ℕ) (y : R → Digit) :
    ℕ → List I → Prop
  | base {p : R} {i : I} (first : order p = 0) (top : starts A order 0 i)
       (active : A p i ≠ 0) : Ladder A order y 1 [i]
  | step {n : ℕ} {l : List I} (old : Ladder A order y n l)
      {p : R} {i j : I} {d : Digit} (hi : i ∉ j :: l) (hj : j ∉ l)
      (next : order p = n) (fi : starts A order n i) (fj : starts A order n j)
      (nz : A p i ≠ 0) (hd : d ≠ 0) (w : A p j * d = A p i)
      (op : dot y (column A j) * d = -dot y (column A i)) :
      Ladder A order y (n+1) (i :: j :: l)

variable {A : R → I → Digit} {order : R → ℕ} {y : R → Digit} {n : ℕ} {l : List I}

lemma ladder_size (e : Ladder A order y n l) : l.Nodup ∧ l.length + 1 = 2*n := by
  induction e with
  | base => simp
  | step old hi hj _ _ _ _ _ _ _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨hi,List.nodup_cons.mpr ⟨hj,ih.1⟩⟩,?_⟩
    simp only [List.length_cons]
    omega

variable [Fintype I]

theorem ladder_pay (e : Ladder A order y n l) (inj : Injective order) :
    CanPay A y l (low order n) := by
  induction e with
  | base hp top nz => exact one_payment _ _ _ (low_line A order _ _ hp inj top nz)
  | step old hi hj next fi fj nz hd w op ih =>
    exact pair_payment A y hi hj ih hd op (low_pair A order inj next fi fj nz w)

/-- A certificate using just a triangular sequence and one spare column.
    There is no requirement that either member of a pair be seen by y. -/
structure Staircase (A : R → I → Digit) (order : R → ℕ) (y : R → Digit)
    (n : ℕ) (l : List I) (i : I) : Prop where
  unique : Injective order
  done : ∀ r, order r < n
  run : Ladder A order y n l
  spare : i ∉ l
  seen : dot y (column A i) ≠ 0

theorem staircase_prescribe {i : I} (e : Staircase A order y n l i)
    (c : R → Digit) {s : I → Digit} (hs : Live s) :
    ∃ t, Live t ∧ resultVec A t = c ∧ ∀ a, a ∉ i :: l → t a = s a := by
  apply pay_frozen A y e.spare e.seen _ c hs
  exact fun t _ h => ladder_pay e.run e.unique t
    (fun x hx => False.elim (Nat.not_le_of_lt (e.done x) hx)) h

variable [Fintype D] {G : Hypermap D} {b : D → Bool} {u : D → Digit}

theorem staircase_colour (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (root : D) (p : R → D)
    (all : ∀ x, b x = true → G.cface root x ∨ ∃ y, G.cface (p y) x)
    {j : D → I} (hj : Grouped G u j) {i : I}
    (cert : Staircase (fun z => matrix G u j (p z)) order y n l i) : G.FourColorable := by
  have hs : Live (fun _ : I => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  obtain ⟨s,hs0,eq,_⟩ := staircase_prescribe cert 0 hs
  have hf := vary_flux hu hj hs0
  apply colour_pins hp h hb hf
  apply leave_one hp hc h hb hf root (r := (Finset.univ : Finset R).toList.map p)
  · intro x hx
    rcases all x hx with e|⟨a,ha⟩
    · exact Or.inl e
    · exact Or.inr ⟨p a,List.mem_map.mpr
        ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩,ha⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rw [read_matrix]
    exact congrFun eq a

end Xinghan.Plane
