structure solidityLinkLib :> solidityLinkLib =
struct

open HolKernel boolLib solidityCoreTheory keccakTheory

type key = string * string
type site = {offset : int, key : key}
type image = {bytes : int list, sites : site list}
exception LinkError of string

val field = JSONUtil.lookupField
fun object (JSON.OBJECT xs) =
      if length (Lib.mk_set (map #1 xs)) = length xs then xs
      else raise LinkError "duplicate link reference key"
  | object _ = raise LinkError "expected a link reference object"

fun libraries_in (source, value) =
  List.mapPartial (fn node =>
    if JSONUtil.asString (field node "nodeType") = "ContractDefinition" andalso
       JSONUtil.asString (field node "contractKind") = "library"
    then SOME ((source, JSONUtil.asString (field node "name")),
               JSONUtil.asIntInf (field node "id"))
    else NONE)
    (JSONUtil.arrayMap I (field (field value "ast") "nodes"))

fun library_declarations output =
  List.concat (map libraries_in (object (field output "sources")))

fun qualified_name (source, name) = source ^ ":" ^ name

fun key_term (source, name) =
  list_mk_comb (prim_mk_const {Thy = "solidityAST", Name = "LibraryKey"},
    map stringSyntax.fromMLstring [source, name])

fun strict_hex code =
  let
    fun digit c =
      if #"0" <= c andalso c <= #"9" then Char.ord c - Char.ord #"0"
      else
        let val lower = Char.toLower c in
          if #"a" <= lower andalso lower <= #"f" then Char.ord lower - Char.ord #"a" + 10
          else raise LinkError "non-hexadecimal byte or unaccounted library placeholder"
        end
    fun decode i bytes =
      if i = size code then rev bytes
      else decode (i + 2) (16 * digit (String.sub (code, i)) +
                             digit (String.sub (code, i + 1)) :: bytes)
  in
    if size code mod 2 = 0 then decode 0 []
    else raise LinkError "odd bytecode length"
  end

fun placeholder key =
  let
    val byte_ty = wordsSyntax.mk_int_word_type 8
    val name = listSyntax.mk_list
      (map (fn c => wordsSyntax.mk_wordii (Char.ord c, 8)) (explode (qualified_name key)),
       byte_ty)
    val keccak = prim_mk_const {Thy = "keccak", Name = "Keccak_256_w64"}
    val hash = cv_transLib.cv_eval (mk_comb (keccak, name))
    val bytes = List.take (fst (listSyntax.dest_list (rhs (concl hash))), 17)
    fun hex byte = StringCvt.padLeft #"0" 2 (Int.fmt StringCvt.HEX
      (wordsSyntax.uint_of_word byte))
  in
    "__$" ^ String.map Char.toLower (String.concat (map hex bytes)) ^ "$__"
  end

fun read_image declared obj =
  let
    val code = JSONUtil.asString (field obj "object")
    val limit = size code div 2
    fun parse_site key marker node =
      let
        val offset = JSONUtil.asIntInf (field node "start")
        val width = JSONUtil.asIntInf (field node "length")
        val () = if width = 20 andalso 0 <= offset andalso offset + width <= IntInf.fromInt limit
                 then () else raise LinkError ("invalid library site for " ^ qualified_name key)
        val start = IntInf.toInt offset
        val () = if String.substring (code, 2 * start, 40) = marker then ()
                 else raise LinkError ("library placeholder mismatch for " ^ qualified_name key)
      in {offset = start, key = key} end
    fun parse_library source (name, refs) =
      let
        val key = (source, name)
        val () = if List.exists (fn expected => expected = key) declared then ()
                 else raise LinkError ("undeclared library " ^ qualified_name key)
        val entries = JSONUtil.arrayMap I refs
      in
        if null entries then raise LinkError ("empty link references for " ^ qualified_name key)
        else map (parse_site key (placeholder key)) entries
      end
    val sites = Listsort.sort (fn (a : site, b : site) => Int.compare (#offset a, #offset b))
      (List.concat (map (fn (source, libs) => List.concat
         (map (parse_library source) (object libs))) (object (field obj "linkReferences"))))
    fun decode pos [] = strict_hex (String.extract (code, 2 * pos, NONE))
      | decode pos (({offset, ...} : site) :: rest) =
          if offset < pos then raise LinkError "overlapping library sites"
          else strict_hex (String.substring (code, 2 * pos, 2 * (offset - pos))) @
               List.tabulate (20, K 0) @ decode (offset + 20) rest
  in
    {bytes = decode 0 sites, sites = sites}
  end

fun read_plain_image obj =
  {bytes = strict_hex (JSONUtil.asString (field obj "object")), sites = []}

fun bytes (image : image) = #bytes image
fun sites (image : image) = #sites image
fun sites_term (image : image) =
  let
    fun site {offset, key} =
      pairSyntax.mk_pair (numSyntax.term_of_int offset, key_term key)
  in listSyntax.mk_list (map site (#sites image),
       pairSyntax.mk_prod (numSyntax.num, type_of (key_term ("", "")))) end

end
