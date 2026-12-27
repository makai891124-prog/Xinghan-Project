import ThirteenCrossParts

/-! 沿同组边和一个异组公共邻点组成的三角形切开。两侧共享三点与两条跨组边。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def trio (x y a i : V) := i = x ∨ i = y ∨ i = a

theorem trio_clique (xy : G.edge x y) (xa : G.edge x a) (ya : G.edge y a) :
    ∀ i j, trio x y a i → trio x y a j → i ≠ j → G.edge i j := by
  intro i j
  have p := G.symm xy
  have q := G.symm xa
  have r := G.symm ya
  unfold trio
  grind only

theorem trio_list (sup : Supports G s) (xy : G.edge x y) (xa : G.edge x a)
    (ya : G.edge y a) :
    (piece s (trio x y a)).Perm [x,y,a] := by
  have ne (i j) (e : G.edge i j) : i ≠ j := by rintro rfl; exact G.irr _ e
  apply (List.perm_ext_iff_of_nodup (support_piece sup _).1
    (by simp [ne _ _ xy,ne _ _ xa,ne _ _ ya])).mpr
  intro i
  have e := sup.2 _ _ xy
  have f := sup.2 _ _ xa
  simp only [mem_piece,trio,List.mem_cons,List.not_mem_nil,or_false]
  grind only

theorem trio_score (sup : Supports G s) (xy : G.edge x y) (xa : G.edge x a)
    (ya : G.edge y a) (same : h x = h y) (diff : h x ≠ h a) :
    (piece s (trio x y a)).length = 3 ∧
    mass (partGraph G (trio x y a)) h (piece s (trio x y a)) = 4 := by
  have perm := trio_list sup xy xa ya
  refine ⟨perm.length_eq,?_⟩
  let J := band (partGraph G (trio x y a)) h
  have e₁ : J.edge x a := ⟨⟨xa,.inl rfl,.inr (.inr rfl)⟩,diff⟩
  have e₂ : J.edge y a := ⟨⟨ya,.inr (.inl rfl),.inr (.inr rfl)⟩,same ▸ diff⟩
  have e₃ : ¬J.edge x y := fun e => e.2 same
  change degreeSum J.edge _ = _
  rw [degreeSum_perm _ perm,degreeSum_cons,degreeSum_cons,degreeSum_cons,
    degree_cons,degree_cons,degree_cons,ite_eq_left e₁,ite_eq_left e₂,ite_eq_right e₃]
  rfl

def smaller (V : Type) (h : V → Bool) (n : Nat) :=
  ∀ (J : Graph V) (r : List V), r.length < n →
    Planar J → triangular J → Supports J r → 3 ≤ r.length → bound J h r

theorem cut_score (pl : Planar G) (fill : triangular G) (sup : Supports G s)
    (xy : G.edge x y) (xa : G.edge x a) (ya : G.edge y a)
    (same : h x = h y) (diff : h x ≠ h a)
    (mb : b ∈ s) (mc : c ∈ s)
    (nb : avoid3 x y a b) (nc : avoid3 x y a c)
    (gap : ¬Walk G.edge (avoid3 x y a) b c) (ih : smaller V h s.length) :
    bound G h s := by
  let K := trio x y a
  let T := Walk G.edge (avoid3 x y a) b
  let A i := K i ∨ T i
  let B i := ¬T i
  have dx (i) (w : T i) : ¬K i := by
    have t := w.ends
    unfold K trio
    unfold avoid3 at t
    grind only
  have both (i) : K i ↔ A i ∧ B i := by
    have t := dx i
    unfold A B
    grind only
  have p (i) : A i ∨ B i := by unfold A B; grind only
  have grow (i j) (e : G.edge i j) (t : T i) : A j := by
    by_cases k : K j
    · exact .inl k
    exact .inr (t.step (.inl e) (by unfold K trio at k; unfold avoid3; grind only))
  have bl (i j) (e : G.edge i j) (ai : A i) (off : ¬A j) : K i :=
    ai.resolve_right (fun ti => off (grow _ _ e ti))
  have br (i j) (e : G.edge i j) (bi : B i) (off : ¬B j) : K i :=
    (grow j i (G.symm e) (Classical.byContradiction off)).resolve_right bi
  have L := shorter (A := A) mc (by unfold A K trio T; unfold avoid3 at nc; grind only)
  have R := shorter (A := B) mb (fun u => u (.start nb))
  obtain ⟨n,w⟩ := trio_score sup xy xa ya same diff
  have use (D : V → Prop) (dk : ∀ i, K i → D i)
      (f : ∀ i j, G.edge i j → D i → ¬D j → K i)
      (m : (piece s D).length < s.length) : bound (partGraph G D) h (piece s D) := by
    have n' : (piece s K).length ≤ (piece s D).length := by
      apply (support_piece sup K).1.length_le_of_subset
      intro i hi
      obtain ⟨u,v⟩ := mem_piece.mp hi
      exact mem_piece.mpr ⟨u,dk i v⟩
    apply ih (partGraph G D) _ m (planarMinor pl (.sub fun _ _ z => z.1))
      (fill.restrict (trio_clique xy xa ya) (.inl rfl) dk f) (support_piece sup _)
    exact n ▸ n'
  have g := use A (fun i t => ((both i).mp t).1) bl L
  have f := use B (fun i t => ((both i).mp t).2) br R
  have cm := mass_parts h s p both bl br
  have cn := count_parts s p both
  unfold bound at *
  unfold K at cm cn
  omega

end Xinghan.Joint.Crossing
