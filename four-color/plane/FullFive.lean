import ReachLocked

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {i x : V} {A : Reduction.Graph V}

def usesAll (a c d b i : V) (f : V → Hue) :=
  ∀ v, f a = v ∨ f c = v ∨ f d = v ∨ f b = v ∨ f i = v

structure FullFive (R : V → V → Prop) (a c d b i : V) : Prop where
  arc : ArcFour R a c d b
  goal : ∀ f, Kempe.Proper R f → usesAll a c d b i f
  first : Noncrossing R a c b i
  last : Noncrossing R b d a i
  near : Adj R a i
  far : Adj R i b

lemma force_separate (p : Kempe.Proper R f)
    (full : ∀ g, Kempe.Proper R g → usesAll a c d b i g)
    (nc : Noncrossing R a c b i) (cm : f c = m) (dn : f d = n)
    (bu : f b = u) (um : u ≠ m) (_un : u ≠ n) (nm : n ≠ m) :
    ¬Link R f n u a b := by
  intro h
  obtain ⟨v,vm,vn,vu⟩ := Kempe.three_miss m n u
  have eq : f i = v := by
    rcases full f p v with t | t | t | t | t
    · exact (h.begins.elim (fun e => vn (t.symm.trans e)) (fun e => vu (t.symm.trans e))).elim
    · exact (vm (t.symm.trans cm)).elim
    · exact (vn (t.symm.trans dn)).elim
    · exact (vu (t.symm.trans bu)).elim
    · exact t
  have other : ¬ Link R f v m i c := by
    intro q
    apply nc
    refine ⟨_,_,h,Kempe.reverse_link q,?_⟩
    rintro j (s|s) (t|t)
    · exact nm (s.symm.trans t)
    · exact vn (t.symm.trans s)
    · exact um (s.symm.trans t)
    · exact vu (t.symm.trans s)
  have sa : switchAt R f v m i a ≠ v := by
    rcases h.begins with t|t
    · exact fun x => vn (x.symm.trans (keep_off n t vn nm.symm))
    · exact fun x => vu (x.symm.trans (keep_off u t vu um.symm))
  have sc := (keep_far other).trans cm
  have sd := keep_off (R:=R) (j:=i) n dn vn nm.symm
  have sb := keep_off (R:=R) (j:=i) u bu vu um.symm
  have si := (switch_read (R:=R) f i v m).mpr eq
  rcases full _ (Kempe.switchAt_proper p v m i) v with t|t|t|t|t
  · exact sa t
  · exact vm (t.symm.trans sc)
  · exact vn (t.symm.trans sd)
  · exact vu (t.symm.trans sb)
  · exact vm (t.symm.trans si)

lemma other_fifth (t : usesAll a c d b i f) (cm : f c = m) (dn : f d = n)
    (w : FourNames m n u v) (h : binPair a b u u f) : f i = v := by
  rcases t v with e | e | e | e | e
  · exact (w.uv (h.1.symm.trans e)).elim
  · exact (w.mv (cm.symm.trans e)).elim
  · exact (w.nv (dn.symm.trans e)).elim
  · exact (w.uv (h.2.symm.trans e)).elim
  · exact e

end Xinghan.Plane
