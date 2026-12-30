import TestedGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

/-- A three-edge walk and the obstruction to joining opposite pairs
    by two disjoint paths, as on four vertices in cyclic order on a face. -/
structure ArcFour (R : V → V → Prop) (a c d b : V) : Prop where
  left : Adj R a c
  mid : Adj R c d
  right : Adj R d b
  order : Noncrossing R a c d b

/-- The middle two names are fixed. At either end accept any switch
    that leaves the middle names unchanged. -/
structure EndFamily (R : V → V → Prop) (a c d b : V) (m n : Hue) (F : Tables V) : Prop where
  valid : ∀ f ∈ F, Kempe.Proper R f
  fixC : ∀ f ∈ F, f c = m
  fixD : ∀ f ∈ F, f d = n
  stable : ∀ f ∈ F, ∀ j, j = a ∨ j = b → ∀ u v, switchAt R f u v j c = m →
    switchAt R f u v j d = n → switchAt R f u v j ∈ F

def binPair (a b : V) (u v : Hue) (f : V → Hue) := f a = u ∧ f b = v

def entries (F : Tables V) (a b : V) (u v : Hue) := (F.filter (binPair a b u v)).card

def hasPair (R : V → V → Prop) (a b : V) (f : V → Hue) := ∃ u v, Link R f u v a b

lemma adj_tone (p : Kempe.Proper R f) (h : Adj R a b) : f a ≠ f b :=
  h.elim (fun e => p e) (fun e => (p e).symm)

lemma keep_off (w : Hue) (p : f b = w) (e : u ≠ w) (g : v ≠ w) :
    switchAt R f u v j b = w :=
  (Kempe.outside_paint_iff e g f _ b).mpr p

lemma keep_far (h : ¬ Link R f u v a b) : switchAt R f u v a b = f b :=
  Kempe.paint_out h

lemma no_two_pairs (k : ArcFour R a c d b)
    (nm : n ≠ m) (nv : n ≠ v) (um : u ≠ m) (uv : u ≠ v)
    (p : Link R f n u a d) (q : Link R f m v b c) : False := by
  apply k.order
  refine ⟨_,_,p,Kempe.reverse_link q,?_⟩
  rintro i (h|h) (t|t)
  · exact nv (h.symm.trans t)
  · exact nm (h.symm.trans t)
  · exact uv (h.symm.trans t)
  · exact um (h.symm.trans t)

lemma left_bins (k : EndFamily R a c d b m n F)
    (nm : n ≠ m) (um : u ≠ m) (nw : n ≠ w) (uw : u ≠ w) :
    let T := F.filter fun f => ¬ Link R f n u a d
    entries T a b n w = entries T a b u w := by
  let L := fun f => ¬ Link R f n u a d
  let B := (F.filter L).filter fun f => f b = w
  have cls (f) (hf : f ∈ B) : switchAt R f n u a ∈ B := by
    obtain ⟨hf,fb⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf,r⟩ := Finset.mem_filter.mp hf
    have t := keep_off (R:=R) (j:=a) m (k.fixC _ hf) nm um
    have e := (keep_far r).trans (k.fixD _ hf)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨k.stable _ hf _ (.inl rfl) _ _ t e,
      mt (Kempe.link_switchAt_iff _ _ _ _ _ _ _).mp r⟩,keep_off w fb nw uw⟩
  have eq := equal_by_switch cls
  have convert' (t : Hue) : siteCount B a t = entries (F.filter L) a b t w := by
    unfold entries siteCount B
    congr 1
    ext f
    simp only [Finset.mem_filter,binPair]
    tauto
  exact (convert' n).symm.trans (eq.trans (convert' u))

end Xinghan.Plane
