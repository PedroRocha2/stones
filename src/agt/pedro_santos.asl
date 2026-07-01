// ===========================================================================
// Agente "Stones"  -  Pedro Rocha dos Santos  -  Paradigmas de Programacao (Jason)
// ===========================================================================

/* Crenca inicial: minha ultima remocao (controla a elegibilidade da adicao).
   0 no inicio => nao posso adicionar antes de remover algo > 1. */
myLast(0).

/* Objetivo inicial do template (mantido). */
!start.

+!start : true
    <- .print("agente Stones pronto.").
    
// ---------------------------------------------------------------------------
// INICIO DE PARTIDA: o sinal 'start' chega ~0.4s antes do round 0.
// Reinicio o estado e (re)construo a tabela de Grundy para o S desta partida.
// ---------------------------------------------------------------------------
+start <-
    .abolish(gready);
    .abolish(g(_,_));
    .abolish(gmax(_));
    .abolish(myLast(_));
    +myLast(0);
    !buildTable(0).

// Constroi a tabela de Grundy g(0..Bound) e guarda como crencas g(N,V).
// Faz algumas tentativas caso torres/numeros ainda nao tenham sido percebidos.
+!buildTable(Tries) : Tries > 6.            // desiste: jogo seguira por !safe
+!buildTable(Tries) : Tries <= 6 <-
    .findall(Sv, possibleNumber(Sv), SList);
    .findall(St, tower(_, St), StoneL);
    if (SList \== [] & StoneL \== []) {
        .max(StoneL, MaxSt);
        Bound = MaxSt + 30;                 // margem para eventuais adicoes
        if (Bound > 250) { B2 = 250; } else { B2 = Bound; }
        .abolish(g(_,_));
        +g(0, 0);
        !buildG(1, B2, SList);
        .abolish(gmax(_));
        +gmax(B2);
        .abolish(gready);
        +gready;
        .print("tabela de Grundy pronta ate ", B2, " (S=", SList, ").");
    } else {
        .wait(80);
        T2 = Tries + 1;
        !buildTable(T2);
    }.

// g(N) = mex{ g(N-s) : s em S, s<=N } ; preenche em ordem crescente.
+!buildG(N, Max, _) : N > Max.
+!buildG(N, Max, SList) : N <= Max <-
    !predVals(SList, N, Vals);
    !mex(Vals, 0, G);
    +g(N, G);
    N1 = N + 1;
    !buildG(N1, Max, SList).

// Coleta os valores de Grundy dos predecessores g(N-s) para s em S, s<=N.
+!predVals([], _, []) : true.
+!predVals([S|T], N, [V|R]) : S <= N <-
    Idx = N - S;
    ?g(Idx, V);
    !predVals(T, N, R).
+!predVals([S|T], N, R) : S > N <-
    !predVals(T, N, R).

// menor inteiro >= 0 ausente de uma lista (mex).
+!mex(Vals, M, M) : not .member(M, Vals).
+!mex(Vals, M, G) : .member(M, Vals) <-
    M1 = M + 1;
    !mex(Vals, M1, G).

// ---------------------------------------------------------------------------
// PERCEPCAO DE TURNO
// ---------------------------------------------------------------------------
// Minha vez (meu nome == jogador do round atual): decido e jogo.
+round(N, WhoPlays) : .my_name(Me) & .term2string(Me, WhoPlays) <-
    !turn.

// Vez do adversario: nao faco nada.
+round(N, WhoPlays) : .my_name(Me) & .term2string(Me, MeStr) & MeStr \== WhoPlays.

// Plano de reparo: se QUALQUER coisa em !turn falhar (tabela nao pronta,
// torre fora da tabela, etc.), jogo de forma segura. Garante uma jogada legal.
-!turn <- !safe.

// ---------------------------------------------------------------------------
// DECISAO DO TURNO (estrategia de Grundy + Nim misere)
// ---------------------------------------------------------------------------
+!turn <-
    ?gready;                                 // falha -> reparo -> !safe
    ?gmax(GM);
    .findall(St0, tower(_, St0), StoneL);
    .max(StoneL, MaxSt);
    if (MaxSt > GM) {
        // alguma torre cresceu alem da tabela (raro): jogada segura.
        !safe;
    } else {
        !sumList(StoneL, Total);
        .findall([Ta, Sa], tower(Ta, Sa), TList);
        !scan(TList, X, Big, One);           // X=XOR dos Grundy, Big=#(>=2), One=#(==1)
        .findall([Tc, Stc, Sc],
                 (tower(Tc, Stc) & Stc > 0 & possibleNumber(Sc) & Sc <= Stc),
                 Cands);
        !findRemoval(Cands, X, Big, One, Total, RMove);
        if (RMove \== none) {
            !commit(RMove);
        } else {
            ?myLast(ML);
            if (ML > 1) {
                H = ML div 2;
                !findAdd(TList, X, Big, One, H, GM, AMove);
                if (AMove \== none) {
                    !commit(AMove);
                } else {
                    !safe;                   // perdendo: prolonga
                }
            } else {
                !safe;                       // perdendo e sem adicao: prolonga
            }
        }
    }.

// soma de uma lista de inteiros.
+!sumList([], 0) : true.
+!sumList([H|T], S) <-
    !sumList(T, St);
    S = H + St.

// percorre as torres e calcula XOR dos Grundy, contagem de Grundy>=2 e ==1.
+!scan([], 0, 0, 0) : true.
+!scan([[_, St]|T], X, Big, One) <-
    !scan(T, Xt, Bt, Ot);
    ?g(St, GV);
    !bxor(GV, Xt, X);
    if (GV >= 2) { Big = Bt + 1; } else { Big = Bt; }
    if (GV == 1) { One = Ot + 1; } else { One = Ot; }.

// Procura a PRIMEIRA remocao legal que entregue posicao perdedora ao oponente
// (e que NAO esvazie a mesa). Retorna move(rm,T,S) ou none.
+!findRemoval([], _, _, _, _, none) : true.
+!findRemoval([[T, St, S]|Rest], X, Big, One, Total, Move) <-
    New = St - S;
    ?g(St, A);
    ?g(New, B);
    !bxor(X, A, X1);
    !bxor(X1, B, X2);                        // X2 = XOR apos trocar Grundy A por B
    if (A >= 2) { Bg1 = Big - 1; } else { Bg1 = Big; }
    if (B >= 2) { Bg2 = Bg1 + 1; } else { Bg2 = Bg1; }
    if (A == 1) { On1 = One - 1; } else { On1 = One; }
    if (B == 1) { On2 = On1 + 1; } else { On2 = On1; }
    Empty = Total - S;                       // ==0 => esvaziaria a mesa (eu perderia)
    if (Bg2 > 0) {
        if (X2 == 0) { OL = 1; } else { OL = 0; }
    } else {
        Par = On2 mod 2;
        if (Par == 1) { OL = 1; } else { OL = 0; }
    }
    if (Empty > 0 & OL == 1) {
        Move = move(rm, T, S);
    } else {
        !findRemoval(Rest, X, Big, One, Total, Move);
    }.

// Procura a PRIMEIRA adicao que entregue posicao perdedora ao oponente.
// Adicionar nunca esvazia a mesa. Retorna move(add,T,H) ou none.
+!findAdd([], _, _, _, _, _, none) : true.
+!findAdd([[T, St]|Rest], X, Big, One, H, GM, Move) <-
    NS = St + H;
    if (NS > GM) {
        !findAdd(Rest, X, Big, One, H, GM, Move);
    } else {
        ?g(St, A);
        ?g(NS, B);
        !bxor(X, A, X1);
        !bxor(X1, B, X2);
        if (A >= 2) { Bg1 = Big - 1; } else { Bg1 = Big; }
        if (B >= 2) { Bg2 = Bg1 + 1; } else { Bg2 = Bg1; }
        if (A == 1) { On1 = One - 1; } else { On1 = One; }
        if (B == 1) { On2 = On1 + 1; } else { On2 = On1; }
        if (Bg2 > 0) {
            if (X2 == 0) { OL = 1; } else { OL = 0; }
        } else {
            Par = On2 mod 2;
            if (Par == 1) { OL = 1; } else { OL = 0; }
        }
        if (OL == 1) {
            Move = move(add, T, H);
        } else {
            !findAdd(Rest, X, Big, One, H, GM, Move);
        }
    }.

// Executa a jogada escolhida (UMA unica chamada a play por turno) e
// atualiza minha ultima remocao. play() e sempre a ultima acao.
+!commit(move(rm, T, S)) <-
    .abolish(myLast(_));
    +myLast(S);
    play(T, S).
+!commit(move(add, T, _)) <-
    .abolish(myLast(_));
    +myLast(-1);                             // apos adicionar nao posso encadear adicao
    play(T, -1).

// ---------------------------------------------------------------------------
// JOGADA SEGURA (fallback que NUNCA falha e nunca e ilegal)
//   - Total>1 : remove 1 da maior torre (nunca esvazia a mesa).
//   - Total==1: se posso adicionar, ADICIONO para escapar (sobrevivo);
//               senao, sou obrigado a tirar a ultima pedra (derrota legal).
// ---------------------------------------------------------------------------
+!safe <-
    .findall(Sk, tower(_, Sk), StoneL);
    !sumList(StoneL, Total);
    ?myLast(ML);
    if (Total <= 1) {
        if (ML > 1) {
            !towerWithStones(Tx);
            .abolish(myLast(_)); +myLast(-1);
            play(Tx, -1);
        } else {
            !towerWithStones(Ty);
            .abolish(myLast(_)); +myLast(1);
            play(Ty, 1);
        }
    } else {
        !maxTower(Tm);
        .abolish(myLast(_)); +myLast(1);
        play(Tm, 1);
    }.

// uma torre que ainda tem pedras (existe sempre que e minha vez).
+!towerWithStones(T) : tower(T, St) & St > 0.

// torre com mais pedras.
+!maxTower(T) <-
    .findall(Sx, tower(_, Sx), L);
    .max(L, MaxS);
    ?tower(T, MaxS).

// ---------------------------------------------------------------------------
// XOR bit a bit de dois inteiros nao-negativos (Jason nao tem XOR nativo).
// ---------------------------------------------------------------------------
+!bxor(0, B, B) : true.
+!bxor(A, 0, A) : A \== 0.
+!bxor(A, B, R) : A > 0 & B > 0 <-
    Ba = A mod 2;
    Bb = B mod 2;
    A2 = A div 2;
    B2 = B div 2;
    !bxor(A2, B2, Rr);
    Bit = (Ba + Bb) mod 2;
    R = Bit + 2 * Rr.

// ---------------------------------------------------------------------------
{ include("$jacamo/templates/common-cartago.asl") }
{ include("$jacamo/templates/common-moise.asl") }
