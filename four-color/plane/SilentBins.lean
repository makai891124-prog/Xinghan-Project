import NineCells

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

def mute (R : V → V → Prop) (F : Tables V) (a b : V) :=
  F.filter fun f => ¬ hasPair R a b f

lemma has_sym : hasPair R a b f ↔ hasPair R b a f := by
  constructor <;> rintro ⟨u,v,h⟩ <;> exact ⟨v,u,Kempe.reverse_link h⟩

lemma entries_reflect (F : Tables V) (a b : V) (u v : Hue) :
    entries F b a u v = entries F a b v u := by
  unfold entries
  congr 1
  ext f
  simp only [Finset.mem_filter,binPair]
  tauto

lemma mute_reflect (R : V → V → Prop) (F : Tables V) (a b : V) :
    mute R F b a = mute R F a b := by
  ext f
  simp only [mute,Finset.mem_filter,has_sym (R:=R) (a:=b) (b:=a)]

lemma end_reflect (k : EndFamily R a c d b m n F) : EndFamily R b d c a n m F :=
  ⟨k.valid,k.fixD,k.fixC,fun f t j y u v h r => k.stable f t j y.symm u v r h⟩

lemma silent_switch (k : EndFamily R a c d b m n F) (um : u ≠ m) (vm : v ≠ m)
    (stay : ∀ f ∈ mute R F a b, binPair a b u w f → switchAt R f u v a d = n) :
    entries (mute R F a b) a b u w ≤ entries F a b v w := by
  apply Finset.card_le_card_of_injOn (fun f => switchAt R f u v a)
  · intro f hf
    obtain ⟨t,q⟩ := Finset.mem_filter.mp hf
    obtain ⟨h,p⟩ := Finset.mem_filter.mp t
    have no : ¬ Link R f u v a b := fun m => p ⟨u,v,m⟩
    refine Finset.mem_filter.mpr ⟨k.stable _ h _ (.inl rfl) _ _
      (keep_off _ (k.fixC _ h) um vm) (stay _ t q),?_⟩
    exact ⟨(switch_read f a u v).mpr q.1,(keep_far no).trans q.2⟩
  · intro f _ g _ h
    exact (Kempe.switchAt_twice R f u v a).symm.trans
      ((congrArg (fun j => switchAt R j u v a) h).trans (Kempe.switchAt_twice R g u v a))

lemma switch_equal (k : EndFamily R a c d b m n F) (e : Adj R d b)
    (um : u ≠ m) (nm : n ≠ m) :
    entries (mute R F a b) a b u u ≤ entries F a b n u := by
  apply silent_switch k um nm
  intro f h t
  obtain ⟨g,q⟩ := Finset.mem_filter.mp h
  have no : ¬ Link R f u n a d := fun l => q ⟨u,n,l.step e (.inl t.2)⟩
  exact (keep_far no).trans (k.fixD _ g)

lemma switch_different (k : EndFamily R a c d b m n F) (um : u ≠ m) (vm : v ≠ m)
    (un : u ≠ n) (vn : v ≠ n) :
    entries (mute R F a b) a b u v ≤ entries F a b v v := by
  apply silent_switch k um vm
  intro f h _
  exact keep_off _ (k.fixD _ (Finset.mem_filter.mp h).1) un vn

lemma full_arc (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F) :
    entries (mute R F a b) a b n m = 0 := by
  unfold entries
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f t
  obtain ⟨t,h⟩ := Finset.mem_filter.mp t
  obtain ⟨t,p⟩ := Finset.mem_filter.mp t
  apply p
  exact ⟨n,m,.step (.step (.step (.start (.inl h.1)) r.left (.inr (k.fixC _ t)))
    r.mid (.inl (k.fixD _ t))) r.right (.inr h.2)⟩

end Xinghan.Plane
