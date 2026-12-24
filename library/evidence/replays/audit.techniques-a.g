if LoadPackage("fga") <> true then
    Print("Error: the GAP package FGA is required for this replay.\n");
    FORCE_QUIT_GAP(1);
fi;
Print("GAP ", GAPInfo.Version, "\n");
Read("lessons/audit/cas/techniques-a.g");
