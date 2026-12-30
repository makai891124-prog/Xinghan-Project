import Apex

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V} {P Q : V → Prop} {x a b c d e : V}

lemma pass_fifth (hr : Neighbours R) (g : Drawn R) (hs : CoversNames R S)
    (xa : R x a) (xb : R x b) (xc : R x c) (xd : R x d)
    (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (ea : R e a)
    (ac : a ≠ c) (bd : b ≠ d) (ec : e ≠ c)
    (pa : P a) (pc : P c) (pe : P e) (qb : Q b) (qd : Q d)
    (px : ¬P x) (qx : ¬Q x) (apart : ∀ i, P i → Q i → False)
    (p : connect (insideEdge R P) a c) (q : connect (insideEdge R Q) b d) :
    False := by
  obtain ⟨m,h,ns,ma,mc,w,ad,hit⟩ := shrink_path hr g hs (hs _ _ xa).2 ac pa p
  have mx := w _ px
  have away (i : V) (hi : Q i) : m i = i := w i (fun u => apart i u hi)
  have mb := away b qb
  have md := away d qd
  have da : quotientAdj R m d a :=
    ⟨fun t => apart _ pa (t ▸ qd),d,e,de,md,ad e (hr.back _ _ ea) pe ec⟩
  exact square_pass (quotient_undirected hr _) h ns
    (fixed_edge hr mx ma xa) (fixed_edge hr mx mb xb)
    (fixed_edge hr mx mc xc) (fixed_edge hr mx md xd)
    (fixed_edge hr ma mb ab) (fixed_edge hr mb mc bc) (fixed_edge hr mc md cd)
    da hit bd qb qx (apart a pa) (apart c pc)
    (along_more (fun i j pi pj => fixed_edge hr (away i pi) (away j pj)) (fun _ hi => hi) q)

/-- In a planar drawing, the two paths between alternating neighbours
    cannot be carried by disjoint supports off x. The unused rim vertex e
    may belong to either path, or to neither. -/
theorem pentagon_crossing (hr : Neighbours R) (g : Drawn R) (hs : CoversNames R S)
    (xa : R x a) (xb : R x b) (xc : R x c) (xd : R x d) (xe : R x e)
    (ab : R a b) (bc : R b c) (cd : R c d) (de : R d e) (ea : R e a)
    (ac : a ≠ c) (bd : b ≠ d) (ec : e ≠ c) (eb : e ≠ b)
    (pa : P a) (pc : P c) (qb : Q b) (qd : Q d)
    (px : ¬P x) (qx : ¬Q x) (apart : ∀ i, P i → Q i → False)
    (p : connect (insideEdge R P) a c) (q : connect (insideEdge R Q) b d) :
    False := by
  by_cases qe : Q e
  · exact pass_fifth hr g hs xd xc xb xa (hr.back _ _ cd) (hr.back _ _ bc)
      (hr.back _ _ ab) (hr.back _ _ ea) (hr.back _ _ de)
      bd.symm ac.symm eb qd qb qe pc pa qx px (fun i u v => apart i v u)
      (along_back hr q) (along_back hr p)
  apply pass_fifth hr g hs xa xb xc xd ab bc cd de ea ac bd ec
    (P:=fun i => P i ∨ i = e) (Or.inl pa) (Or.inl pc) (Or.inr rfl) qb qd
    (not_or.mpr ⟨px,hr.diff _ _ xe⟩) qx _ _ q
  · intro i hi j
    rcases hi with h|rfl
    · exact apart _ h j
    · exact qe j
  · exact along_more (fun _ _ _ _ r => r) (fun _ u => Or.inl u) p

end Xinghan.Plane
