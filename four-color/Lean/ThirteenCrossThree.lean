import ThirteenCrossRoom

/-! 三条路的内部不能共用外部连通块时，逐条收缩成三角形，得到 K₅ 子式。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def avoid3 (x y c i : V) := i ≠ x ∧ i ≠ y ∧ i ≠ c

theorem three_paths_forbidden (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (xb : G.edge x b) (xc : G.edge x c)
    (ya : G.edge y a) (yb : G.edge y b) (yc : G.edge y c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Walk G.edge (avoid3 x y c) a b)
    (q : Walk G.edge (avoid3 x y a) b c)
    (r : Walk G.edge (avoid3 x y b) a c) : False := by
  let L := outside x y a b c
  have a₀ := (reverse_walk p).ends.1
  have b₀ := p.ends.1
  have c₀ := q.ends.1
  have a₁ := (reverse_walk p).ends.2.1
  have b₁ := p.ends.2.1
  have c₁ := q.ends.2.1
  have P := narrow (K := L) p (by unfold L outside avoid3; grind only)
    (by unfold L outside; grind only)
  have Q := narrow (K := L) q (by unfold L outside avoid3; grind only)
    (by unfold L outside; grind only)
  have R := narrow (K := L) r (by unfold L outside avoid3; grind only)
    (by unfold L outside; grind only)
  have split : ∀ i, arm G L a i → arm G L b i → arm G L c i → False :=
    fun _ => common_hub pl xy xa xb xc ya yb yc ab ac bc (fun _ t => t)
  have pq : carry (room G L a b) (room G L b c) a b x := by
    unfold carry room
    intro i hi
    have t : L i → outside x y a b c i := id
    have f := split i
    unfold outside at t
    grind only
  have pr : carry (room G L a b) (room G L a c) a b x := by
    unfold carry room
    intro i hi
    have t : L i → outside x y a b c i := id
    have f := split i
    unfold outside at t
    grind only
  have qr : carry (room G L b c) (room G L a c) b c x := by
    unfold carry room
    intro i hi
    have t : L i → outside x y a b c i := id
    have f := split i
    unfold outside at t
    grind only
  obtain ⟨H,m₁,e₁,k₁⟩ := promote (avoid_to_cut P
    (by unfold room L outside; grind only)) ab a₀
  have Q' := room_lift Q pq k₁
  have R' := room_lift R pr k₁
  obtain ⟨J,m₂,e₂,k₂⟩ := promote (avoid_to_cut Q'
    (by unfold room L outside; grind only)) bc b₀
  have R'' := room_lift R' qr k₂
  obtain ⟨I,m₃,e₃,k₃⟩ := promote (avoid_to_cut R''
    (by unfold room L outside; grind only)) ac a₀
  have all (i j : V) (hi : i = x ∨ i = y ∨ i = a ∨ i = b ∨ i = c)
      (hj : j = x ∨ j = y ∨ j = a ∨ j = b ∨ j = c)
      (e : G.edge i j) : I.edge i j := by
    apply k₃ _ _ _ _ (k₂ i j _ _ (k₁ i j _ _ e))
    all_goals unfold room L outside; grind only
  have keep₁ : I.edge a b := by
    apply k₃ _ _ _ _ (k₂ a b _ _ e₁)
    all_goals unfold room L outside; grind only
  have keep₂ : I.edge b c := by
    apply k₃ _ _ _ _ e₂
    all_goals unfold room L outside; grind only
  apply (pl I (m₁.trans (m₂.trans m₃))).1
  refine ⟨[x,y,a,b,c],rfl,?_⟩
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq]
  exact ⟨⟨all _ _ (by grind only) (by grind only) xy,all _ _ (by grind only) (by grind only) xa,
    all _ _ (by grind only) (by grind only) xb,all _ _ (by grind only) (by grind only) xc⟩,
    ⟨all _ _ (by grind only) (by grind only) ya,all _ _ (by grind only) (by grind only) yb,
    all _ _ (by grind only) (by grind only) yc⟩,⟨keep₁,e₃⟩,keep₂,fun _ h => h.elim,.nil⟩

end Xinghan.Joint.Crossing
