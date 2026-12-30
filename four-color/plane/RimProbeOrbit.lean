import RimProbePositive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}

structure Hex (R : V → V → Prop) (u : Fin 6 → V) : Prop where
  arc : RimArc R u
  close : Kempe.Adj R (u 5) (u 0)

lemma Hex.near (z : Hex R u) (p : Kempe.Proper R f) : nearSix (f ∘ u) := by
  have e : ∀ {a b : Fin 6}, a.val + 1 = b.val → f (u a) ≠ f (u b) := by
    intro a b h
    exact proper_diff p (z.arc.edge ⟨by omega,by intro i d; omega⟩)
  have a : f (u 5) ≠ f (u 0) := proper_diff p z.close
  exact ⟨e (a:=0) (b:=1) rfl,e (a:=1) (b:=2) rfl,e (a:=2) (b:=3) rfl,
    e (a:=3) (b:=4) rfl,e (a:=4) (b:=5) rfl,a⟩

def inkStep (R : V → V → Prop) (f g : V → Hue) : Prop :=
  swapStep R f g ∨ ∃ σ : Hue ≃ Hue, g = σ ∘ f

lemma turn_keeps (p : Kempe.Proper R f) (k : inkStep R f g) : Kempe.Proper R g := by
  rcases k with r|⟨σ,rfl⟩
  · exact keeps_proper (connect_of_rel r) p
  · exact fun _ _ e => σ.injective.ne (p e)

lemma turns_keep (p : Kempe.Proper R f) (k : connect (inkStep R) f g) : Kempe.Proper R g := by
  induction k with
  | refl => exact p
  | tail _ a ih => exact turn_keeps ih a

def Stable (R : V → V → Prop) (T : Tables V) : Prop :=
  ∀ f ∈ T, ∀ g, inkStep R f g → g ∈ T

def Sealed (u : Fin 6 → V) (T : Tables V) : Prop :=
  ∀ f ∈ T, ∀ x y, ¬gap (f ∘ u) x y

variable [Fintype V]

lemma Hex.to_patch (z : Hex R u) (p : ∀ f ∈ T, Kempe.Proper R f)
    (w : Stable R T) (q : Sealed u T) : Patch (allEdges R) u T := by
  refine ⟨rim_disk z.arc,any_union ?_,fun _ m => z.near (p _ m),
    fun σ _ m => w _ m _ (.inr ⟨σ,rfl⟩),q⟩
  intro b g m x
  rw [single_switch_eq]
  exact w _ m _ (.inl ⟨b,x,rfl⟩)

def sector (R : V → V → Prop) (f : V → Hue) : Tables V :=
  Finset.univ.filter (connect (inkStep R) f)

lemma sector_mem : g ∈ sector R f ↔ connect (inkStep R) f g :=
  ⟨fun a => (Finset.mem_filter.mp a).2,fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩

lemma sector_stable (R : V → V → Prop) (f : V → Hue) : Stable R (sector R f) :=
  fun _ m _ k => sector_mem.mpr (connect_trans (sector_mem.mp m) (connect_of_rel k))

lemma table_stable (R : V → V → Prop) : Stable R (validRows (allEdges R)) :=
  fun _ m _ k => rim_rows.mpr (turn_keeps (rim_rows.mp m) k)

theorem sector_profile (z : Hex R u) (a : Kempe.Proper R f)
    (s : Sealed u (sector R f)) :
    0 < scale u (sector R f) ∧
    (∀ t, nearSix t → Law u (sector R f) t) ∧
    ∀ t, (∃ g, connect (inkStep R) f g ∧ g ∘ u = t) ↔ nearSix t ∧ 3 ≤ shared t := by
  have h := z.to_patch (fun _ m => turns_keep a (sector_mem.mp m)) (sector_stable R f) s
  have q : (sector R f).Nonempty := ⟨f,sector_mem.mpr (connect_refl _)⟩
  refine ⟨h.positive q,fun _ n => h.intersection n,?_⟩
  intro t
  rw [← h.characterize q]
  simp only [sector_mem]

end Frontier

end Xinghan.Plane
