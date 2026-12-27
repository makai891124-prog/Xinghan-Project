import ThirteenCrossMass

/-! 分块后同时对支撑表和跨组边应用容斥。重叠部分稍后取一个三角形。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

noncomputable def piece (s : List V) (A : V → Prop) :=
  s.filter (fun i => decide (A i))

theorem mem_piece : a ∈ piece s A ↔ a ∈ s ∧ A a := by simp [piece]

theorem support_piece (sup : Supports G s) (A : V → Prop) :
    Supports (partGraph G A) (piece s A) :=
  ⟨sup.1.filter _, fun _ _ e => ⟨mem_piece.mpr ⟨(sup.2 _ _ e.1).1,e.2.1⟩,
    mem_piece.mpr ⟨(sup.2 _ _ e.1).2,e.2.2⟩⟩⟩

theorem shorter (mx : x ∈ s) (off : ¬ A x) :
    (piece s A).length < s.length := by
  have one (l : List V) : (piece l A).length ≤ l.length := List.filter_sublist.length_le
  induction s with
  | nil => simp at mx
  | cons u t ih =>
    by_cases au : A u
    · have ne : x ≠ u := fun h => off (h.symm ▸ au)
      have w := ih ((List.mem_cons.mp mx).resolve_left ne)
      simpa [piece,au] using w
    simpa [piece,au] using Nat.lt_succ_of_le (one t)

theorem count_parts (s : List V) (p : ∀ i, A i ∨ B i) (both : ∀ i, K i ↔ A i ∧ B i) :
    (piece s A).length + (piece s B).length = s.length + (piece s K).length := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    have u := p v
    have q := both v
    unfold piece at *
    simp only [List.filter_cons,List.length_cons]
    by_cases t : A v <;> by_cases r : B v <;> simp [q,t,r] <;> grind only

theorem piece_degree {J : Graph V} (ok : ∀ x y, J.edge x y → A x ∧ A y) :
    degreeSum J.edge (piece s A) = degreeSum J.edge s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases ax : A x
    · have eq : piece (x :: s) A = x :: piece s A := by simp [piece,ax]
      have eq' : neighbors J.edge (piece s A) x = neighbors J.edge s x := by
        unfold neighbors piece
        rw [List.filter_filter]
        apply List.filter_congr
        intro i _
        by_cases e : J.edge x i
        · simp [e,(ok _ _ e).2]
        simp [e]
      rw [eq,degreeSum_cons,degreeSum_cons,ih,eq']
    have eq : piece (x :: s) A = piece s A := by simp [piece,ax]
    have none : neighbors J.edge s x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun i hi => ax (ok _ _ (Euler.mem_neighbors.mp hi).2).1
    rw [eq,ih,degreeSum_cons,none]
    simp

theorem piece_mass (G : Graph V) (h : V → Bool) (A : V → Prop) (s : List V) :
    mass (partGraph G A) h (piece s A) = mass (partGraph G A) h s :=
  piece_degree (fun _ _ e => e.1.2)

theorem four_graphs {J L : Graph V}
    (inc : ∀ i j, (H.edge i j ↔ G.edge i j ∨ J.edge i j) ∧
      (L.edge i j ↔ G.edge i j ∧ J.edge i j)) (s : List V) :
    degreeSum G.edge s + degreeSum J.edge s = degreeSum H.edge s + degreeSum L.edge s := by
  have deg (i : V) (t : List V) :
      (neighbors G.edge t i).length + (neighbors J.edge t i).length =
      (neighbors H.edge t i).length + (neighbors L.edge t i).length := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      rw [degree_cons,degree_cons,degree_cons,degree_cons]
      have w := inc i j
      grind only
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [degreeSum_cons,degreeSum_cons,degreeSum_cons,degreeSum_cons]
    have := deg i s
    omega

theorem mass_parts (h : V → Bool) (s : List V)
    (p : ∀ i, A i ∨ B i) (both : ∀ i, K i ↔ A i ∧ B i)
    (boundA : ∀ i j, G.edge i j → A i → ¬ A j → K i)
    (boundB : ∀ i j, G.edge i j → B i → ¬ B j → K i) :
    mass (partGraph G A) h (piece s A) + mass (partGraph G B) h (piece s B) =
      mass G h s + mass (partGraph G K) h (piece s K) := by
  rw [piece_mass,piece_mass,piece_mass]
  apply four_graphs
  intro i j
  have f := boundA i j
  have g := boundB i j
  have a := both i
  have b := both j
  have t := p i
  have q := p j
  simp only [band,partGraph]
  grind only

end Xinghan.Joint.Crossing
