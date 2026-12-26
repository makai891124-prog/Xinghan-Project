import SharedLimit

/-!
# 六条对边的配对

按初始 A、D 方向将两份边表分别配对。若有一条边能正反消去，
剩下两对端点至多留下一个四步闭走。若没有这类边，从任意一条边
沿两份表交替前进，直至用完全部六条边。顶点仍允许重复。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

def Setup.ring6 (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c)
    (a b d e g h : V) : Prop :=
  (fs.flatMap (P.collarAt i)).Perm [(a,b),(b,d),(d,e),(e,g),(g,h),(h,a)]

theorem Setup.rotate6 (R : P.ring6 fs i a b d e g h) : P.ring6 fs i b d e g h a :=
  R.trans (List.perm_append_comm (l₁ := [(a,b)]) (l₂ := [(b,d),(d,e),(e,g),(g,h),(h,a)]))

theorem Setup.ring6_edges (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (R : P.ring6 fs i a b d e g h) :
    P.collar i a b ∧ P.collar i b d ∧ P.collar i d e ∧ P.collar i e g ∧
      P.collar i g h ∧ P.collar i h a := by
  have get {u z : V} (m : (u,z) ∈ [(a,b),(b,d),(d,e),(e,g),(g,h),(h,a)]) :=
    P.mem_collar surface (R.mem_iff.mpr m)
  exact ⟨get (by simp),get (by simp),get (by simp),get (by simp),get (by simp),get (by simp)⟩

theorem Setup.ring6_sum (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h) :
    P.net fs σ i = P.weight σ a b + P.weight σ b d + P.weight σ d e +
      P.weight σ e g + P.weight σ g h + P.weight σ h a := by
  rw [P.collar_sum hs surface,Ten.perm_sum (R.map (fun t => P.weight σ t.1 t.2))]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

def Setup.split6 (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c)
    (a b d e g h : V) : Prop :=
  (fs.flatMap (P.collarAt i)).Perm [(a,b),(b,d),(d,e),(e,a),(g,h),(h,g)]

theorem Setup.rotate_split6 (R : P.split6 fs i a b d e g h) : P.split6 fs i b d e a g h :=
  R.trans (List.perm_append_comm_assoc [(a,b)] [(b,d),(d,e),(e,a)] [(g,h),(h,g)])

theorem Setup.split6_edges (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (R : P.split6 fs i a b d e g h) :
    P.collar i a b ∧ P.collar i b d ∧ P.collar i d e ∧ P.collar i e a ∧
      P.collar i g h ∧ P.collar i h g := by
  have get {u z : V} (m : (u,z) ∈ [(a,b),(b,d),(d,e),(e,a),(g,h),(h,g)]) :=
    P.mem_collar surface (R.mem_iff.mpr m)
  exact ⟨get (by simp),get (by simp),get (by simp),get (by simp),get (by simp),get (by simp)⟩

theorem Setup.split6_sum (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h) :
    P.net fs σ i = P.weight σ a b + P.weight σ b d + P.weight σ d e +
      P.weight σ e a := by
  rw [P.collar_sum hs surface,Ten.perm_sum (R.map (fun t => P.weight σ t.1 t.2))]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have := P.weight_skew σ g h
  omega

theorem three_cycle (pos neg : List (Edge V)) (len : pos.length = 3)
    (left : (pos.map Prod.fst).Perm (neg.map Prod.fst))
    (right : (pos.map Prod.snd).Perm (neg.map Prod.snd))
    (apart : ¬ ∃ t, t ∈ pos ∧ t ∈ neg) :
    ∃ a b d e g h, (pos ++ neg.map Prod.swap).Perm [(a,b),(b,d),(d,e),(e,g),(g,h),(h,a)] := by
  obtain ⟨⟨a,b⟩,p,rfl⟩ := List.exists_cons_of_length_pos (l := pos) (by omega)
  obtain ⟨⟨d,z⟩,db,ez⟩ := List.mem_map.mp (right.mem_iff.mp List.mem_cons_self)
  change z = b at ez
  subst z
  have n₁ := List.perm_cons_erase db
  have diff : a ≠ d := by
    intro eq
    subst d
    exact apart ⟨_,List.mem_cons_self,db⟩
  have dl' := left.trans (n₁.map Prod.fst)
  have tail : d ∈ p.map Prod.fst := (List.mem_cons.mp
    (dl'.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm diff)
  obtain ⟨⟨z,e⟩,de,ez⟩ := List.mem_map.mp tail
  change z = d at ez
  subst z
  have p₁ := (List.perm_cons_erase de).cons (a,b)
  have last : ∃ w h, ((a,b)::p).Perm [(a,b),(d,e),(w,h)] := by
    have l := p₁.length_eq
    simp only [List.length_cons] at l len
    obtain ⟨⟨w,h⟩,r,eq⟩ := List.exists_cons_of_length_pos (l := p.erase (d,e)) (by omega)
    rw [eq] at p₁ l
    simp only [List.length_cons] at l
    rw [List.eq_nil_of_length_eq_zero (l := r) (by omega)] at p₁
    exact ⟨w,h,p₁⟩
  obtain ⟨w,h,p₂⟩ := last
  have cut : [e,h].Perm ((neg.erase (d,b)).map Prod.snd) :=
    (List.perm_cons b).mp (((p₂.map Prod.snd).symm.trans right).trans (n₁.map Prod.snd))
  obtain ⟨⟨g,z⟩,ge,ez⟩ := List.mem_map.mp (cut.mem_iff.mp List.mem_cons_self)
  change z = e at ez
  subst z
  have n₂ := List.perm_cons_erase ge
  have fin : [h].Perm (((neg.erase (d,b)).erase (g,e)).map Prod.snd) :=
    (List.perm_cons e).mp (cut.trans (n₂.map Prod.snd))
  have ones := List.perm_singleton.mp fin.symm
  have lastN : ∃ u, neg.Perm [(d,b),(g,e),(u,h)] := by
    have q := n₁.trans (n₂.cons (d,b))
    cases neq : ((neg.erase (d,b)).erase (g,e)) with
    | nil => rw [neq] at ones; contradiction
    | cons r rs =>
      obtain ⟨u,t⟩ := r
      rw [neq] at q ones
      simp at ones
      obtain ⟨rfl,rfl⟩ := ones
      exact ⟨u,q⟩
  obtain ⟨u,n₃⟩ := lastN
  have rest : [a,w].Perm [g,u] := (List.perm_cons d).mp
    ((List.Perm.swap a d [w]).trans (((p₂.map Prod.fst).symm.trans left).trans (n₃.map Prod.fst)))
  rcases two_orders rest with ⟨ga,uw⟩|⟨gw,ua⟩
  · subst u
    exact (apart ⟨(w,h),p₂.mem_iff.mpr (by simp),n₃.mem_iff.mpr (by simp)⟩).elim
  · subst g u
    refine ⟨a,b,d,e,w,h,(p₂.append (n₃.map Prod.swap)).trans ?_⟩
    exact .cons _ ((List.perm_middle (l₁ := [(d,e),(w,h)]) (a := (b,d))
      (l₂ := [(e,w),(h,a)])).trans (.cons _ (.cons _ (.swap _ _ _))))

theorem three_pairing (pos neg : List (Edge V)) (len : pos.length = 3)
    (left : (pos.map Prod.fst).Perm (neg.map Prod.fst))
    (right : (pos.map Prod.snd).Perm (neg.map Prod.snd)) :
    pos.Perm neg ∨ ∃ a b d e g h,
      (pos ++ neg.map Prod.swap).Perm [(a,b),(b,d),(d,e),(e,g),(g,h),(h,a)] ∨
      (pos ++ neg.map Prod.swap).Perm [(a,b),(b,d),(d,e),(e,a),(g,h),(h,g)] := by
  by_cases yes : ∃ t, t ∈ pos ∧ t ∈ neg
  · obtain ⟨⟨g,h⟩,mp,mn⟩ := yes
    have p := List.perm_cons_erase mp
    have n := List.perm_cons_erase mn
    have l := p.length_eq
    rw [List.length_cons] at l
    have sub (f : Edge V → V) (perm : (pos.map f).Perm (neg.map f)) :
        ((pos.erase (g,h)).map f).Perm ((neg.erase (g,h)).map f) :=
      (List.perm_cons (f (g,h))).mp (((p.map f).symm.trans perm).trans (n.map f))
    rcases short_pairing (pos.erase (g,h)) (neg.erase (g,h)) (by omega)
      (sub _ left) (sub _ right) with same|⟨a,b,d,e,R⟩
    · exact .inl ((p.trans (same.cons _)).trans n.symm)
    · refine .inr ⟨a,b,d,e,g,h,.inr ((p.append (n.map Prod.swap)).trans ?_)⟩
      have move := List.perm_middle (a := (h,g)) (l₁ := pos.erase (g,h))
        (l₂ := (neg.erase (g,h)).map Prod.swap)
      exact (move.cons (g,h)).trans (((R.cons _).cons _).trans
        (List.perm_append_comm (l₁ := [(g,h),(h,g)]) (l₂ := [(a,b),(b,d),(d,e),(e,a)])))
  · obtain ⟨a,b,d,e,g,h,R⟩ := three_cycle pos neg len left right yes
    exact .inr ⟨a,b,d,e,g,h,.inl R⟩

/-- 非零时剩下六步闭走，或四步闭走和一对反向边。
    后一对虽在数值上相消，仍要单独检查它是否提供入口。 -/
theorem Setup.six_cases (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 6) (nz : P.net fs σ i ≠ 0) :
    ∃ a b d e g h, (P.ring6 fs i a b d e g h ∨ P.split6 fs i a b d e g h) ∧
      stamp (P.history σ a) 0 := by
  have large : ¬ P.short fs i := fun k => nz (P.short_zero hs surface links k)
  unfold Setup.short at large
  obtain ⟨pos,neg,order,left,right⟩ := P.collar_margins hs surface i
  have len : pos.length = neg.length := by simpa using left.length_eq
  have bd : pos.length = 3 := by
    have size := order.length_eq
    rw [List.length_append,List.length_map] at size
    omega
  rcases three_pairing pos neg bd left right with p|⟨a,b,d,e,g,h,R|R⟩
  · apply (nz _).elim
    let W := fun t : Edge V => P.weight σ t.1 t.2
    have balance := Ten.sum_opposite W (P.weight_skew σ) neg
    rw [P.collar_sum hs surface,Ten.perm_sum (order.map W),List.map_append,List.sum_append,
      Ten.perm_sum (p.map W),balance]
    omega
  · have ring : P.ring6 fs i a b d e g h := order.trans R
    obtain ⟨ab,bd,_⟩ := P.ring6_edges surface ring
    rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab) (P.collar_avoid hs bd) with m|m
    · exact ⟨a,b,d,e,g,h,.inl ring,m⟩
    · exact ⟨b,d,e,g,h,a,.inl (P.rotate6 ring),m⟩
  · have ring : P.split6 fs i a b d e g h := order.trans R
    obtain ⟨ab,bd,_⟩ := P.split6_edges surface ring
    rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab) (P.collar_avoid hs bd) with m|m
    · exact ⟨a,b,d,e,g,h,.inr ring,m⟩
    · exact ⟨b,d,e,a,g,h,.inr (P.rotate_split6 ring),m⟩

end Xinghan.Joint
